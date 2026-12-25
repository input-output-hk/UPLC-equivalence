"""Process-level checks for stdout, exit codes, argument errors and supervision.

Functional acceptance, model replay and context tests live in Tests/Equivalence/*.lean.
"""

import hashlib
import json
import contextlib
import sys
import os
import re
from pathlib import Path
import selectors
import shutil
import signal
import subprocess
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/uplc_equiv"
# Export verification includes Lean elaboration and SMT preprocessing.
LEAN_PROOF_EXPORT_TIMEOUT = 180


def data_at(path):
    term = "c"
    for index in path:
        fields = f"[(force (force (builtin sndPair))) [(builtin unConstrData) {term}]]"
        for _ in range(index):
            fields = f"[(force (builtin tailList)) {fields}]"
        term = f"[(force (builtin headList)) {fields}]"
    return term


def reject_if(condition):
    return ("(lam c (force [[[(force (builtin ifThenElse)) " + condition +
            "] (delay (error))] (delay (con unit ()))]))")


def reject_data_at(path, expected):
    return reject_if(f"[[(builtin equalsData) {data_at(path)}] (con data ({expected}))]")


@contextlib.contextmanager
def fake_z3(mode):
    """Protocol-level solver doubles make timeout/unknown tests deterministic."""
    with tempfile.TemporaryDirectory(prefix="uplc fake solver ") as directory:
        solver = Path(directory) / "z3"
        solver.write_text(f"#!{sys.executable}\n" + """
import sys
import time
if '-version' in sys.argv:
    print('Z3 version 5.3.4 - test solver')
    raise SystemExit(0)
mode = MODE
command = ''
balance = 0
for line in sys.stdin:
    command += line
    balance += line.count('(') - line.count(')')
    if balance > 0:
        continue
    if command.startswith('(check-sat'):
        if mode == 'error':
            print('(error "test solver failure")', flush=True)
            raise SystemExit(1)
        if mode == 'block':
            time.sleep(30)
        print('unknown', flush=True)
    elif command.startswith('(get-info :reason-unknown'):
        print('(:reason-unknown "' + mode + '")', flush=True)
    elif command.startswith('(set-simplifier'):
        pass  # Z3's set-simplifier extension does not print success.
    elif command.startswith('(exit'):
        break
    else:
        print('success', flush=True)
    command = ''
    balance = 0
""".replace('MODE', repr(mode)))
        solver.chmod(0o755)
        yield {**os.environ, 'PATH': directory + os.pathsep + os.environ.get('PATH', '')}


@contextlib.contextmanager
def portfolio_z3(default_mode, seeded_mode='real'):
    """Inject worker timing/failures through a proxy that retains real Z3 models."""
    real_z3 = shutil.which('z3')
    if real_z3 is None:
        raise RuntimeError('Portfolio tests require z3 on PATH')
    fixture = ROOT / 'equivalence/test_fixtures/z3_proxy.py'
    with tempfile.TemporaryDirectory(prefix='uplc portfolio solver ') as directory:
        solver = Path(directory) / 'z3'
        solver.write_text(f'#!{sys.executable}\n' + fixture.read_text())
        solver.chmod(0o755)
        yield {
            **os.environ,
            'PATH': directory + os.pathsep + os.environ.get('PATH', ''),
            'UPLC_TEST_Z3_REAL': real_z3,
            'UPLC_TEST_Z3_DEFAULT_MODE': default_mode,
            'UPLC_TEST_Z3_SEEDED_MODE': seeded_mode,
        }, Path(directory)


class CheckerProcess(unittest.TestCase):
    def test_blueprint_inputs_and_lean_export(self):
        script = ROOT / "equivalence/examples/fibonacci/Plinth_1.67.0.0_Unisay.cbor_hex"
        code = script.read_text().strip()
        validator = {
            "id": "fib",
            "title": "Fibonacci example",
            "redeemer": {"schema": {"dataType": "integer"}},
            "compiledCode": code,
            "hash": hashlib.blake2b(b"\x03" + bytes.fromhex(code), digest_size=28).hexdigest(),
        }
        blueprint = {
            "preamble": {"title": "Example", "version": "1.0.0", "plutusVersion": "v3"},
            "validators": [validator],
        }
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "plutus.json"
            named = Path(directory) / "blueprint.txt"
            emitted = Path(directory) / "check.lean"
            path.write_text(json.dumps(blueprint))

            def check(left, right, *args):
                result = subprocess.run(
                    [str(CLI), str(left), str(right), "--mode", "function", "--json", *args],
                    cwd=ROOT, capture_output=True, text=True, timeout=30,
                )
                return result.returncode, json.loads(result.stdout)

            status, report = check(path, script, "--emit-lean", str(emitted))
            self.assertEqual(status, 0, report)
            self.assertEqual(report["verdict"], "equivalent")
            checked = subprocess.run(
                ["lake", "env", "lean", str(emitted)],
                cwd=ROOT, capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

            other_code = (script.parent / "Plinth_1.61.0.0_Unisay.cbor_hex").read_text().strip()
            self.assertNotEqual(other_code, code)
            blueprint["validators"].insert(0, {
                **validator, "id": "other", "title": "Other example", "compiledCode": other_code,
                "hash": hashlib.blake2b(b"\x03" + bytes.fromhex(other_code), digest_size=28).hexdigest(),
            })
            named.write_text(json.dumps(blueprint))
            status, report = check(script, named, "--format-new", "blueprint")
            self.assertEqual(status, 3, report)
            self.assertIn("multiple validators with compiledCode", report["explanation"])
            for selector in ("fib", "Fibonacci example"):
                status, report = check(script, named, "--format-new", "blueprint",
                                       "--validator-new", selector)
                self.assertEqual(status, 0, report)
                self.assertEqual(report["derived_queries"]["function_equivalent"], "program_identity")

            export = Path(directory) / "evidence"
            named_bytes = named.read_bytes()
            status, report = check(path, named, "--format-new", "blueprint",
                                   "--validator-new", "fib", "--emit-assurance", str(export))
            self.assertEqual(status, 0, report)
            assurance_path = export / "assurance.json"
            assurance = json.loads(assurance_path.read_text())
            claim = assurance["properties"][0]
            evidence = claim["evidence"][0]
            self.assertEqual(claim["scope"]["validators"], ["fib"])
            self.assertEqual(evidence["outcome"], "verified")
            self.assertEqual(evidence["scriptHash"], validator["hash"])
            self.assertEqual(assurance["blueprint"]["hash"]["digest"],
                             hashlib.sha256(named_bytes).hexdigest())
            artifact = export / evidence["artifact"]["uri"]
            self.assertEqual(evidence["artifact"]["hash"]["digest"],
                             hashlib.sha256(artifact.read_bytes()).hexdigest())
            comparison = json.loads(artifact.read_text())
            self.assertEqual(comparison["old"]["scriptHash"], validator["hash"])
            self.assertEqual(comparison["new"]["scriptHash"], validator["hash"])
            self.assertEqual(comparison["result"], report)
            self.assertEqual(comparison["settings"]["inputs"], "integer")
            self.assertEqual(named.read_bytes(), named_bytes)
            self.assertEqual(path.read_text(), json.dumps({**blueprint, "validators": [validator]}))
            status, report = check(path, named, "--format-new", "blueprint",
                                   "--validator-new", "fib", "--emit-assurance", str(export))
            self.assertEqual(status, 3, report)
            self.assertIn("already exists", report["explanation"])
            self.assertEqual(json.loads(assurance_path.read_text()), assurance)

            verify = Path(directory) / "verify.lean"
            verify.write_text("import PlutusCore.UPLC\n"
                              f"#verify_blueprint Comparison {json.dumps(str(assurance_path))}\n")
            checked = subprocess.run(
                ["lake", "env", "lean", str(verify)], cwd=ROOT,
                capture_output=True, text=True, timeout=30,
            )
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertIn("natural-language only", checked.stdout + checked.stderr)

            status, report = check(path, script, "--language", "PlutusV2")
            self.assertEqual(status, 3, report)
            self.assertIn("this input uses PlutusV2", report["explanation"])

    def test_progress_identifies_query_order_without_polluting_json(self):
        for skip in [False, True]:
            with self.subTest(skip=skip), tempfile.TemporaryDirectory() as directory:
                old, new = Path(directory) / "old.uplc", Path(directory) / "new.uplc"
                for path in (old, new):
                    path.write_text("(program 1.1.0 (lam c (con unit ())))")
                result = subprocess.run([str(CLI), str(old), str(new), "--format", "textual",
                    "--budget", "1000000", "10000", "--json",
                    *(["--skip-old-rejected", "--verbose"] if skip else [])],
                    cwd=ROOT, capture_output=True, text=True, timeout=30)
                report = json.loads(result.stdout)
                self.assertEqual((result.returncode, report["verdict"]), (0, "preserved"), report)
                self.assertFalse(report['bounded'])
                self.assertEqual(report['step_limit_kind'], 'analysis_guard')
                if skip:
                    stages = ["Starting: loading OLD script", "Starting: loading NEW script",
                              "Starting: constructing a ledger-model-valid domain witness",
                              "Starting: preparing symbolic checker",
                              "Skipping: old_rejected (--skip-old-rejected)",
                              "Starting: proving OLD-to-NEW acceptance preservation [acceptance_preserved]",
                              "Skipping: no_acceptance_regression (derived from acceptance_preserved)",
                              "Starting: validating replay witnesses and classifying results"]
                else:
                    stages = ["Loading scripts", "Checking for a ledger-valid input",
                              "Preparing symbolic checker", "Checking OLD → NEW preservation",
                              "  Preprocessing", "  Valid", "Checking OLD acceptance",
                              "  Confirmed by replay", "Checking results"]
                    self.assertNotIn("Skipping:", result.stderr)
                    self.assertNotIn("acceptance_preserved", result.stderr)
                offset = 0
                for stage in stages:
                    position = result.stderr.find(stage, offset)
                    self.assertGreaterEqual(position, offset, result.stderr)
                    offset = position + len(stage)
                if skip:
                    self.assertNotIn("checking whether OLD rejects every input", result.stderr)
                self.assertNotIn("[uplc_equiv]", result.stdout)
                self.assertNotIn("[uplc_equiv]", result.stderr)
                times = []
                for line in result.stderr.splitlines():
                    match = re.match(r"^\[(\d+\.\d{3})s\] ", line)
                    self.assertIsNotNone(match, line)
                    times.append(float(match.group(1)))
                self.assertTrue(times, result.stderr)
                self.assertEqual(times, sorted(times))

    def solver_case(self, env, *, timeout=5, wall_timeout=10, json_output=True):
        with tempfile.TemporaryDirectory() as directory:
            paths = [Path(directory) / 'old.uplc', Path(directory) / 'new.uplc']
            for path, value in zip(paths, [42, 43]):
                term = reject_data_at([2, 1, 0], f"I {value}")
                path.write_text(f"(program 1.1.0 {term})")
            return subprocess.run([str(CLI), *(str(p) for p in paths),
                '--inputs', 'valid-context', '--bounded', '--steps', '1000', '--timeout', str(timeout),
                '--max-inputs', '1', '--max-outputs', '1', '--max-signers', '1',
                '--wall-timeout', str(wall_timeout), *(['--json'] if json_output else [])],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=wall_timeout+8)

    def test_solver_timeout_is_distinguished_from_other_unknown(self):
        for reason in ['timeout', 'incomplete']:
            with self.subTest(reason=reason), fake_z3(reason) as env:
                result = self.solver_case(env)
                report = json.loads(result.stdout)
                self.assertEqual(result.returncode, 2, report)
                diagnostic = report['query_diagnostics']['acceptance_preserved']
                self.assertEqual(diagnostic['phase'], 'z3')
                self.assertEqual(diagnostic['reason'], reason)
                self.assertEqual(diagnostic['status'], 'timeout' if reason == 'timeout' else 'unknown')
                if reason == 'timeout':
                    self.assertIn('Z3 timed out after 5s', result.stderr)
                    self.assertLess(result.stderr.index('Translating to SMT'), result.stderr.index('Z3 solving'))
                else:
                    self.assertNotIn('timed out', result.stderr)
        with fake_z3('timeout') as env:
            result = self.solver_case(env, json_output=False)
            self.assertIn('OLD → NEW preservation: Z3 timed out after 5s', result.stdout)
            self.assertIn('Execution step bound: 1,000', result.stdout)
        with fake_z3('error') as env:
            result = self.solver_case(env)
            report = json.loads(result.stdout)
            self.assertEqual(result.returncode, 3, report)
            self.assertIn('test solver failure', report['explanation'])
            self.assertNotIn('broken pipe', report['explanation'])

    def test_wall_timeout_identifies_z3(self):
        with fake_z3('block') as env:
            result = self.solver_case(env, timeout=15, wall_timeout=5)
        report = json.loads(result.stdout)
        self.assertEqual(result.returncode, 2, report)
        self.assertEqual(report['timeout']['phase'], 'z3')
        self.assertEqual(report['timeout']['query'], 'acceptance_preserved')
        self.assertIn('during Z3 solving', report['explanation'])

    def test_wall_timeout_identifies_preprocessing(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new = Path(directory) / 'loop.uplc', Path(directory) / 'unit.uplc'
            old.write_text('(program 1.1.0 (lam c [(lam x [x x]) (lam x [x x])]))')
            new.write_text('(program 1.1.0 (lam c (con unit ())))')
            result = subprocess.run([str(CLI), str(old), str(new), '--input', 'valid-context',
                '--bounded', '--steps', '1000000000', '--wall-timeout', '4', '--json'],
                cwd=ROOT, capture_output=True, text=True, timeout=10)
        report = json.loads(result.stdout)
        self.assertEqual(result.returncode, 2, report)
        self.assertEqual(report['timeout']['phase'], 'preprocessing')
        self.assertEqual(report['timeout']['query'], 'acceptance_preserved')
        self.assertIn('during preprocessing', report['explanation'])

    def test_lean_export_embeds_binary_flat_input(self):
        cbor_path = ROOT / "equivalence/examples/fibonacci/Plinth_1.67.0.0_Unisay.cbor_hex"
        cbor = bytes.fromhex(cbor_path.read_text())
        self.assertEqual(cbor[:2], bytes([0x58, len(cbor) - 2]))
        flat = cbor[2:]
        with self.assertRaises(UnicodeDecodeError):
            flat.decode("utf-8")
        with tempfile.TemporaryDirectory() as directory:
            raw = Path(directory) / "fibonacci.flat"
            emitted = Path(directory) / "check.lean"
            raw.write_bytes(flat)
            result = subprocess.run(
                [str(CLI), str(raw), str(cbor_path), "--mode", "function",
                 "--format-old", "flat", "--emit-lean", str(emitted), "--json"],
                cwd=ROOT, capture_output=True, text=True, timeout=15)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (0, "equivalent"), report)
            raw.unlink()
            checked = subprocess.run(["lake", "env", "lean", str(emitted)], cwd=ROOT,
                                     capture_output=True, text=True, timeout=30)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_lean_export_rejects_input_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new = (Path(directory) / name for name in ["old.uplc", "new.uplc"])
            source = "(program 1.1.0 (lam c (con unit ())))"
            for script in [old, new]:
                script.write_text(source)
            for output in [str(old), os.path.join(directory, ".", new.name)]:
                with self.subTest(output=output):
                    result = subprocess.run(
                        [str(CLI), str(old), str(new), "--mode", "function",
                         "--emit-lean", output, "--json"],
                        cwd=ROOT, capture_output=True, text=True, timeout=10)
                    report = json.loads(result.stdout)
                    self.assertEqual((result.returncode, report["verdict"]), (3, "error"), report)
                    self.assertIn("--emit-lean would overwrite an input script", report["explanation"])
                    self.assertEqual(old.read_text(), source)
                    self.assertEqual(new.read_text(), source)

    def test_lean_export_replaces_hard_link_without_changing_input(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new, emitted = (Path(directory) / name for name in ["old.uplc", "new.uplc", "check.lean"])
            source = "(program 1.1.0 (lam c (con unit ())))"
            old.write_text(source)
            new.write_text(source)
            os.link(old, emitted)
            result = subprocess.run(
                [str(CLI), str(old), str(new), "--mode", "function", "--emit-lean", str(emitted), "--json"],
                cwd=ROOT, capture_output=True, text=True, timeout=10)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (0, "equivalent"), report)
            self.assertEqual(old.read_text(), source)
            self.assertFalse(old.samefile(emitted))
            checked = subprocess.run(["lake", "env", "lean", str(emitted)], cwd=ROOT,
                                     capture_output=True, text=True, timeout=30)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_deferred_rejection_export(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            old, new, emitted = root / "old.uplc", root / "new.uplc", root / "rejects.lean"
            old.write_text("(program 1.1.0 (lam c (error)))")
            new.write_text(old.read_text())
            args = [str(CLI), str(old), str(new), "--format", "textual",
                    "--inputs", "valid-context", "--equivalence",
                    "--max-inputs", "1", "--max-outputs", "1", "--max-signers", "1",
                    "--budget", "10000000000", "14000000", "--timeout", "5",
                    "--wall-timeout", "30", "--json"]
            result = subprocess.run(args + ["--verbose", "--emit-lean", str(emitted)], cwd=ROOT,
                                    capture_output=True, text=True, timeout=40)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (4, "vacuously_equivalent"), report)
            self.assertIn("Derived: acceptance_preserved (from old_rejected)", result.stderr)
            self.assertLess(result.stderr.index("[acceptance_preserved]"),
                            result.stderr.index("[old_rejected]"))
            source = emitted.read_text()
            self.assertIn("-- old_rejected\n", source)
            self.assertNotIn("-- new_rejected\n", source)
            self.assertNotIn("-- acceptance_preserved\n", source)
            self.assertNotIn("-- no_acceptance_regression\n", source)
            self.assertIn("(reconstruct-proofs: 0)", source)
            checked = subprocess.run(["lake", "env", "lean", "--memory=8192", str(emitted)],
                                     cwd=ROOT, capture_output=True, text=True, timeout=60)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def invoke(self, left, right, *flags, json_output=True):
        with tempfile.TemporaryDirectory(prefix="uplc cli tests ") as directory:
            # Exercise spaces and quotes while running outside the repository.
            paths = [Path(directory) / 'left "script".uplc', Path(directory) / 'right.uplc']
            for path, term in zip(paths, (left, right)):
                path.write_text(f"(program 1.1.0 {term})")
            result = subprocess.run(
                [str(CLI), "--inputs", "valid-context",
                 "--max-inputs", "1", "--max-outputs", "1", "--max-signers", "1",
                 *(str(path) for path in paths), "--format", "textual",
                 "--budget", "1000000", "10000",
                 "--wall-timeout", "30",
                 *(["--json"] if json_output else []), *flags],
                cwd=directory, capture_output=True, text=True, timeout=90)
            return result.returncode, json.loads(result.stdout) if json_output else result.stdout

    def test_generic_spending_witness_and_export(self):
        inspect = reject_data_at([0, 3], "I 42")
        for symmetric in [False, True]:
            with self.subTest(symmetric=symmetric), tempfile.TemporaryDirectory() as directory:
                emitted = Path(directory) / "acceptance.lean"
                old, new = Path(directory) / 'old "script".uplc', Path(directory) / "new.uplc"
                accept = "(lam c (con unit ()))"
                for path, term in [(old, inspect if symmetric else accept),
                                   (new, accept if symmetric else inspect)]:
                    path.write_text(f"(program 1.1.0 {term})")
                result = subprocess.run([str(CLI), str(old), str(new), "--format", "textual",
                    "--inputs", "valid-context", "--budget", "100000000", "1000000",
                    "--max-inputs", "1", "--max-outputs", "1", "--max-signers", "1",
                    *(["--equivalence"] if symmetric else []),
                    "--timeout", "15", "--wall-timeout", "60", "--emit-lean", str(emitted), "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=70)
                report = json.loads(result.stdout)
                self.assertEqual((result.returncode, report["verdict"]),
                                 (1, "inequivalent" if symmetric else "regression"), report)
                witness = report["counterexample"]
                self.assertTrue(witness["replayed"], report)
                self.assertEqual(witness["old"]["accepts"], not symmetric)
                self.assertEqual(witness["new"]["accepts"], symmetric)
                self.assertEqual(witness["direction"], "new_to_old" if symmetric else "old_to_new")
                checked = subprocess.run(
                    ["lake", "env", "lean", "--memory=8192", str(emitted)],
                    cwd=ROOT, capture_output=True, text=True, timeout=LEAN_PROOF_EXPORT_TIMEOUT)
                self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_configured_context_export_and_scope(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            old, new, emitted = root / "old.uplc", root / "new.uplc", root / "context.lean"
            old.write_text("(program 1.1.0 (lam c (con unit ())))")
            new.write_text(old.read_text())
            result = subprocess.run([str(CLI), str(old), str(new), "--format", "textual",
                "--inputs", "valid-context", "--max-inputs", "3", "--max-outputs", "1",
                "--max-signers", "0", "--bounded", "--steps", "1000",
                "--timeout", "10", "--wall-timeout", "30", "--emit-lean", str(emitted), "--json"],
                cwd=ROOT, capture_output=True, text=True, timeout=40)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (0, "bounded_preserved"), report)
            self.assertEqual(report["context_limits"]["inputs_min"], 0)
            self.assertEqual(report["context_limits"]["inputs_max"], 3)
            self.assertEqual(report["context_limits"]["outputs_max"], 1)
            self.assertEqual(report["context_limits"]["signers_max"], 0)
            self.assertIsNone(report["context_limits"]["integer_bits"])
            self.assertTrue(report["old_acceptance_witness"]["replayed"])
            self.assertTrue(report["old_acceptance_witness"]["ledger_validity"]["valid"])
            self.assertIn("Equivalence.ValidContext", emitted.read_text())
            self.assertIn("Ledger.validArguments", emitted.read_text())
            self.assertIn("valid_context% 3 1 0", emitted.read_text())
            checked = subprocess.run(["lake", "env", "lean", "--memory=8192", str(emitted)],
                                     cwd=ROOT, capture_output=True, text=True, timeout=60)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_text_report_identifies_budget_model_and_witness(self):
        code, output = self.invoke("(lam c (con unit ()))", "(lam c (error))",
                                   json_output=False)
        self.assertEqual(code, 1, output)
        self.assertTrue(output.startswith("Result: Regression"), output)
        self.assertLess(output.index("Counterexample:"), output.index("Comparison:"))
        self.assertIn("Inputs: 0–1", output)
        self.assertIn("Verification:", output)
        self.assertRegex(output, r"Elapsed: [0-9]+\.[0-9]{3}s")
        self.assertIn('Analysis step limit: 100,000 (exhaustion alone is inconclusive)', output)
        self.assertIn('Budget: 1,000,000 CPU, 10,000 memory', output)
        self.assertIn("Cost model: bundled post-Conway E", output)
        self.assertIn("Counterexample:", output)
        self.assertIn("Replay: confirmed", output)
        self.assertIn("OLD: accepts (unit)", output)
        self.assertIn("NEW: rejects (error)", output)
        self.assertIn("Ledger validation: valid (ledger model)", output)
        self.assertIn("Context:", output)
        self.assertIn("Spending input:", output)
        self.assertIn("Fee:", output)
        self.assertIn("Inputs:", output)
        self.assertIn("Outputs:", output)
        self.assertNotIn('"fields":', output)

    def test_generic_export_contains_one_goal_per_query(self):
        for symmetric in [False, True]:
            with self.subTest(symmetric=symmetric), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                old, new, emitted = root / "old.uplc", root / "new.uplc", root / "check.lean"
                for path in [old, new]:
                    path.write_text("(program 1.1.0 (lam c (con unit ())))")
                result = subprocess.run([str(CLI), str(old), str(new), "--format", "textual",
                    "--inputs", "valid-context",
                    "--max-inputs", "1", "--max-outputs", "1", "--max-signers", "1",
                    "--budget", "100000000", "1000000", "--wall-timeout", "30",
                    *(["--equivalence"] if symmetric else []),
                    "--emit-lean", str(emitted), "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=60)
                report = json.loads(result.stdout)
                self.assertEqual((result.returncode, report["verdict"]),
                                 (0, "equivalent" if symmetric else "preserved"), report)
                # Each generic domain has one goal per query. Derived
                # no-regression and skipped rejection queries are omitted.
                source = emitted.read_text()
                names = ["acceptance_preserved"]
                if symmetric:
                    names += ["reverse_acceptance_preserved"]
                for name in names:
                    self.assertEqual(source.count(f"-- {name}\n"), 1)
                for name in ["no_acceptance_regression", "reverse_no_acceptance_regression",
                             "old_rejected", "new_rejected"]:
                    self.assertNotIn(f"-- {name}\n", source)
                checked = subprocess.run(["lake", "env", "lean", "--memory=8192", str(emitted)],
                                         cwd=ROOT, capture_output=True, text=True, timeout=60)
                self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def portfolio_case(self, env=None, jobs=('-j2',), timeout=5, seed=None, flags=()):
        return subprocess.run([str(CLI),
            'equivalence/examples/uplc-optimize/choose-list-empty.uplc',
            'equivalence/examples/uplc-optimize/choose-list-empty-opt.uplc',
            '--mode', 'function', '--timeout', str(timeout), '--wall-timeout', '10',
            *jobs, *([] if seed is None else ['--seed', str(seed)]), *flags, '--json'],
            cwd=ROOT, env=env, capture_output=True, text=True, timeout=15)

    def assert_portfolio_stopped(self, directory, workers):
        receipts = list(directory.glob('*.json'))
        # A fast winner can cancel a wrapper before its interpreter starts
        # and records its PID. Every wrapper that did start must be reaped.
        self.assertGreater(len(receipts), 0)
        self.assertLessEqual(len(receipts), workers)
        for receipt in receipts:
            for pid in json.loads(receipt.read_text()):
                with self.assertRaises(ProcessLookupError, msg=f'Portfolio process {pid} leaked'):
                    os.kill(pid, 0)

    def test_portfolio_starting_seed_single_worker(self):
        for seed in [0, 42, 4294967295]:
            with self.subTest(seed=seed), portfolio_z3('real', 'real') as (env, directory):
                emitted = directory / 'checked.lean'
                result = self.portfolio_case(env, jobs=('-j1',), seed=seed,
                                             flags=('--emit-lean', str(emitted)))
                report = json.loads(result.stdout)
                self.assertEqual(result.returncode, 1, report)
                self.assertTrue(report['counterexample']['replayed'])
                self.assertEqual((report['solver_seed'], report['solver_workers']), (seed, 1))
                self.assertEqual([int(p.read_text()) for p in directory.glob('*.seed')], [seed])
                self.assertIn(f'(random-seed: {seed})', emitted.read_text())
                self.assert_portfolio_stopped(directory, 1)

    def test_portfolio_starting_seed_offsets_every_worker(self):
        with portfolio_z3('unknown', 'unknown') as (env, directory):
            emitted = directory / 'checked.lean'
            result = self.portfolio_case(env, jobs=('-j4',), seed=42,
                                         flags=('--emit-lean', str(emitted)))
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report['verdict']), (2, 'inconclusive'), report)
            self.assertEqual(report['solver_seed'], 42)
            self.assertEqual(sorted(int(p.read_text()) for p in directory.glob('*.seed')),
                             [42, 43, 44, 45])
            self.assertIn('-- function_equivalent', emitted.read_text())
            self.assertIn('-- #blaster', emitted.read_text())
            self.assertNotIn('(solve-result:', emitted.read_text())
            self.assert_portfolio_stopped(directory, 4)

    def test_portfolio_starting_seed_replays_the_winning_worker(self):
        with portfolio_z3('real', 'real') as (env, directory):
            result = self.portfolio_case(env, seed=42)
            report = json.loads(result.stdout)
            self.assertEqual(result.returncode, 1, report)
            self.assertTrue(report['counterexample']['replayed'])
            diagnostic = report['query_diagnostics']['function_equivalent']
            self.assertIn(diagnostic['winner_seed'], [42, 43])
            self.assertEqual(report['solver_seed'], 42)
            self.assert_portfolio_stopped(directory, 2)

    def test_portfolio_unknown_does_not_hide_replayed_seeded_winner(self):
        for jobs in [('-j2',), ('-j', '2')]:
            with self.subTest(jobs=jobs), portfolio_z3('unknown') as (env, directory):
                emitted = directory / 'checked.lean'
                result = self.portfolio_case(env, jobs, flags=('--emit-lean', str(emitted)))
                report = json.loads(result.stdout)
                self.assertEqual((result.returncode, report['verdict']), (1, 'inequivalent'), report)
                self.assertTrue(report['counterexample']['replayed'])
                self.assertEqual(report['solver_workers'], 2)
                diagnostic = report['query_diagnostics']['function_equivalent']
                self.assertEqual((diagnostic['status'], diagnostic['winner_seed']), ('falsified', 1))
                self.assertIn('(random-seed: 1) (solve-result: 1)', emitted.read_text())
                self.assertEqual(result.stderr.count('  Preprocessing'), 1)
                self.assert_portfolio_stopped(directory, 2)

    def test_portfolio_cancels_blocked_loser(self):
        with portfolio_z3('block') as (env, directory):
            result = self.portfolio_case(env)
            report = json.loads(result.stdout)
            self.assertEqual(result.returncode, 1, report)
            self.assertTrue(report['counterexample']['replayed'])
            self.assertEqual(report['query_diagnostics']['function_equivalent']['winner_seed'], 1)
            self.assert_portfolio_stopped(directory, 2)

    def test_portfolio_reaps_workers_after_model_replay(self):
        with portfolio_z3('real', 'real') as (env, directory):
            result = self.portfolio_case(env, jobs=('-j4',))
            report = json.loads(result.stdout)
            self.assertEqual(result.returncode, 1, report)
            self.assertTrue(report['counterexample']['replayed'])
            self.assert_portfolio_stopped(directory, 4)

    def test_portfolio_stalled_model_does_not_mask_healthy_worker(self):
        with portfolio_z3('block-model', 'real-after-model-request') as (env, directory):
            result = self.portfolio_case(env, timeout=2)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (1, "inequivalent"), report)
            self.assertTrue(report["counterexample"]["replayed"])
            self.assertEqual(report["query_diagnostics"]["function_equivalent"]["winner_seed"], 1)
            self.assertEqual(len(list(directory.glob('*.model'))), 2)
            self.assert_portfolio_stopped(directory, 2)

    def test_portfolio_has_one_deadline_and_reaps_all_workers(self):
        with portfolio_z3('block', 'block') as (env, directory):
            started = time.monotonic()
            result = self.portfolio_case(env, jobs=('-j4',), timeout=1)
            self.assertLess(time.monotonic() - started, 6)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report['verdict']), (2, 'inconclusive'), report)
            diagnostic = report['query_diagnostics']['function_equivalent']
            self.assertEqual((diagnostic['status'], diagnostic['limit_seconds']), ('timeout', 1))
            self.assert_portfolio_stopped(directory, 4)

    def test_solver_replays_quoted_parenthesis_in_data_model(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new = (Path(directory) / name for name in ("old.uplc", "new.uplc"))
            old.write_text("(program 1.1.0 (lam c (con unit ())))")
            reject = reject_if("[[(builtin equalsData) c] (con data (B #28))]")
            new.write_text(f"(program 1.1.0 {reject})")
            for jobs in (1, 2):
                with self.subTest(jobs=jobs):
                    result = subprocess.run(
                        [str(CLI), str(old), str(new), "--mode", "function", "--inputs", "data",
                         f"-j{jobs}", "--timeout", "5", "--wall-timeout", "15", "--json"],
                        cwd=ROOT, capture_output=True, text=True, timeout=20)
                    report = json.loads(result.stdout)
                    self.assertEqual((result.returncode, report["verdict"]), (1, "inequivalent"), report)
                    self.assertTrue(report["counterexample"]["replayed"])
                    self.assertEqual(report["counterexample"]["input"], {"bytes": "28"})

    def test_solver_startup_uses_protocol_without_version_probe(self):
        with portfolio_z3('block-version', 'real') as (env, directory):
            result = self.portfolio_case(env)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (1, "inequivalent"), report)
            self.assertTrue(report["counterexample"]["replayed"])
            self.assert_portfolio_stopped(directory, 2)

    def test_lean_export_comments_out_timed_out_query(self):
        with portfolio_z3('block-options', 'block-options') as (env, directory):
            emitted = directory / 'timed-out.lean'
            result = self.portfolio_case(env, jobs=('-j1',), timeout=1,
                                         flags=('--emit-lean', str(emitted)))
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (2, "inconclusive"), report)
            self.assertEqual(report["query_diagnostics"]["function_equivalent"]["status"], "timeout")
            source = emitted.read_text()
            self.assertIn("-- #blaster (timeout: 1)", source)
            self.assertNotIn("(solve-result:", source)
            checked = subprocess.run(["lake", "env", "lean", str(emitted)], cwd=ROOT,
                                     capture_output=True, text=True, timeout=15)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_solver_deadline_includes_submission_and_model_retrieval(self):
        for jobs, mode, receipt in [(1, 'block-options', '*.options'),
                                    (1, 'block-model', '*.model'), (2, 'block-model', '*.model')]:
            with self.subTest(jobs=jobs, mode=mode), portfolio_z3(mode, mode) as (env, directory):
                started = time.monotonic()
                result = self.portfolio_case(env, jobs=(f'-j{jobs}',), timeout=1)
                self.assertLess(time.monotonic() - started, 6)
                report = json.loads(result.stdout)
                self.assertEqual((result.returncode, report['verdict']), (2, 'inconclusive'), report)
                diagnostic = report['query_diagnostics']['function_equivalent']
                self.assertEqual((diagnostic['status'], diagnostic['limit_seconds']), ('timeout', 1))
                requests = len(list(directory.glob(receipt)))
                self.assertGreaterEqual(requests, 1)
                self.assertLessEqual(requests, jobs)
                self.assert_portfolio_stopped(directory, jobs)

    def test_portfolio_all_unknown_preserves_reason(self):
        with portfolio_z3('unknown', 'unknown') as (env, directory):
            result = self.portfolio_case(env)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report['verdict']), (2, 'inconclusive'), report)
            diagnostic = report['query_diagnostics']['function_equivalent']
            self.assertEqual((diagnostic['status'], diagnostic['reason']), ('unknown', 'incomplete'))
            self.assert_portfolio_stopped(directory, 2)

    def test_portfolio_worker_error_does_not_mask_winner(self):
        with portfolio_z3('error', 'real') as (env, directory):
            result = self.portfolio_case(env)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (1, "inequivalent"), report)
            self.assertTrue(report["counterexample"]["replayed"])
            self.assertEqual(report["query_diagnostics"]["function_equivalent"]["winner_seed"], 1)
            self.assert_portfolio_stopped(directory, 2)

    def test_portfolio_retries_model_read_on_worker_error(self):
        with portfolio_z3('error-model', 'error-model') as (env, directory):
            result = self.portfolio_case(env)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (3, "error"), report)
            self.assertIn("Unexpected EOF while reading SMT response", report["explanation"])
            self.assertEqual(len(list(directory.glob('*.model'))), 2)
            self.assert_portfolio_stopped(directory, 2)

    def test_portfolio_protocol_errors_remain_tool_errors(self):
        with portfolio_z3('error', 'block') as (env, directory):
            result = self.portfolio_case(env)
            report = json.loads(result.stdout)
            self.assertEqual(result.returncode, 3, report)
            self.assertIn('test solver failure', report['explanation'])
            self.assertNotIn('broken pipe', report['explanation'])
            self.assert_portfolio_stopped(directory, 2)

    def test_function_mapping_replay_and_export(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            module = directory / "Encodings.lean"
            module.write_text("""import Equivalence.Mapping
open Equivalence
def encoded : Mapping (Int × Bool) Int where
  valid := fun (n, b) => b && n > 3
  inputOld := fun (n, _) => [.Integer n]
  inputNew := fun (n, _) => [.Data (.I (n + 1))]
  outputOld := fun _ c => match c with
    | .Integer n => some n
    | _ => none
  outputNew := fun _ c => match c with
    | .Data (.I n) => some (n - 1)
    | _ => none
def broken : Mapping (Int × Bool) Int := { encoded with
  outputNew := fun _ c => match c with
    | .Data (.I n) => some n
    | _ => none }
def undecodable : Mapping (Int × Bool) Int := { encoded with
  outputOld := fun _ _ => none, outputNew := fun _ _ => none }
def extra : Mapping Int PlutusCore.UPLC.Term.Const :=
  Mapping.inputs (fun _ => []) (fun n => [.Integer n])
def invalidBytes : Mapping Int PlutusCore.UPLC.Term.Const :=
  Mapping.inputs (fun _ => [.ByteString ⟨"Ā"⟩]) (fun _ => [.ByteString ⟨"\\x00"⟩])
def invalidNestedBytes : Mapping Int PlutusCore.UPLC.Term.Const :=
  Mapping.inputs (fun _ => [.Data (.List [.B ⟨"\\x00"⟩])]) (fun _ => [.Data (.List [.B ⟨"Ā"⟩])])
def validBytes : Mapping Int PlutusCore.UPLC.Term.Const :=
  Mapping.inputs (fun _ => [.ByteString ⟨"ÿ"⟩]) (fun _ => [.ByteString ⟨"\\x00"⟩])
def distinctTypes : Mapping Int PlutusCore.UPLC.Term.Const :=
  Mapping.inputs (fun _ => [.String "#ff"]) (fun _ => [.ByteString ⟨"ÿ"⟩])
def complexResults : Mapping Int PlutusCore.UPLC.Term.Const := { distinctTypes with
  outputOld := fun _ c => some (.Pair (c, .Unit))
  outputNew := fun _ c => some (.ConstList (.AtomicType .TypeByteString) [c]) }
opaque hidden : Int × Bool → Bool := fun _ => true
def opaqueGuard : Mapping (Int × Bool) Int := { encoded with valid := hidden }
@[implemented_by encoded]
def overridden : Mapping (Int × Bool) Int := broken
""")
            env = dict(os.environ)
            env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(directory), env.get("LEAN_PATH"))))

            def lean(*args):
                result = subprocess.run(["lake", "env", "lean", *args], cwd=ROOT, env=env,
                                        capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

            lean(f"--root={directory}", "-o", str(module.with_suffix(".olean")), str(module))
            script = directory / "identity.uplc"
            script.write_text("(program 1.0.0 (lam x x))")
            emitted = directory / "comparison.lean"

            def check(name, code, *options, inputs="integer,bool"):
                result = subprocess.run(
                    [str(CLI), str(script), str(script), "--mode", "function", "--inputs", inputs,
                     "--mapping", module.stem, name, "--json", *options],
                    cwd=ROOT, env=env, capture_output=True, text=True, timeout=30)
                self.assertEqual(result.returncode, code, result.stdout + result.stderr)
                return json.loads(result.stdout)

            olean = module.with_suffix(".olean")
            link = directory / "mapping-link.lean"
            link.symlink_to(olean)
            for output in (module, olean, link):
                with self.subTest(output=output.name):
                    original = output.read_bytes()
                    error = check("encoded", 3, "--emit-lean", str(output))
                    self.assertIn("--emit-lean would overwrite a Lean module input", error["explanation"])
                    self.assertEqual(output.read_bytes(), original)
                    self.assertTrue(link.is_symlink())

            # The same script can behave differently under asymmetric mappings.
            encoded = check("encoded", 0)
            self.assertEqual(encoded["verdict"], "equivalent")
            self.assertEqual(encoded["check"], "function outcome and decoded result equality")
            report = check("broken", 1, "--emit-lean", str(emitted))
            self.assertEqual(report["verdict"], "inequivalent")
            witness = report["counterexample"]
            n, flag = witness["input"]
            self.assertTrue(flag and n > 3)
            self.assertEqual(witness["arguments"], {
                "old": [{"kind": "integer", "value": n}],
                "new": [{"kind": "data", "value": {"int": n + 1}}]})
            self.assertEqual(witness["mapped_results"], {"old": n, "new": n + 1})
            self.assertTrue(witness["replayed"])
            # Both mapping modes must use the Lean definition during replay.
            self.assertTrue(check("overridden", 1)["counterexample"]["replayed"])
            self.assertIn("no transparent Lean definition", check("opaqueGuard", 3)["explanation"])
            self.assertIn("solve-result: 1", emitted.read_text())
            lean(str(emitted))
            report = check("undecodable", 2)
            self.assertEqual(report["verdict"], "inconclusive")
            self.assertNotIn("counterexample", report)
            diagnostic = report["diagnostic_counterexample"]
            self.assertFalse(diagnostic["replayed"])
            self.assertIn("decode", diagnostic["reason"])
            self.assertIn("model", diagnostic)
            n, flag = diagnostic["input"]
            self.assertTrue(flag and n > 3)
            self.assertEqual(diagnostic["arguments"], {
                "old": [{"kind": "integer", "value": n}],
                "new": [{"kind": "data", "value": {"int": n + 1}}]})
            self.assertEqual(diagnostic["old"]["result"], {"kind": "integer", "value": n})
            self.assertEqual(diagnostic["new"]["kind"], "success")
            self.assertIn(f"I {n + 1}", diagnostic["new"]["result"]["value"])
            self.assertNotIn("mapped_results", diagnostic)
            for name in ("invalidBytes", "invalidNestedBytes"):
                with self.subTest(mapping=name):
                    report = check(name, 2, inputs="integer")
                    self.assertEqual(report["verdict"], "inconclusive")
                    self.assertNotIn("counterexample", report)
                    self.assertIn("byte range", report["diagnostic_counterexample"]["reason"])
            valid = check("validBytes", 1, inputs="integer")["counterexample"]
            byte = {"kind": "bytestring", "value": "#ff"}
            self.assertEqual(valid["arguments"], {
                "old": [byte], "new": [{"kind": "bytestring", "value": "#00"}]})
            distinct = check("distinctTypes", 1, inputs="integer")["counterexample"]
            string = {"kind": "string", "value": "#ff"}
            self.assertEqual(distinct["arguments"], {"old": [string], "new": [byte]})
            self.assertEqual(distinct["mapped_results"], {"old": string, "new": byte})
            complex_witness = check("complexResults", 1, inputs="integer")["counterexample"]
            for side, kind in (("old", "pair"), ("new", "list")):
                mapped = complex_witness["mapped_results"][side]
                self.assertEqual(mapped["kind"], kind)
                self.assertIsInstance(mapped["value"], str)
                self.assertTrue(mapped["value"])
            self.assertIn("match --inputs", check("encoded", 3, inputs="integer")["explanation"])
            self.assertIn("--split-dispatch", check("encoded", 3, "--split-dispatch")["explanation"])
            preserved = check("extra", 0, "--bounded", inputs="integer")
            self.assertEqual(preserved["verdict"], "bounded_preserved")
            self.assertEqual(preserved["check"], "NEW preserves OLD's decoded results within supplied limits")
            symmetric = check("extra", 1, "--bounded", "--equivalence", inputs="integer")
            self.assertEqual(symmetric["verdict"], "bounded_inequivalent")
            self.assertEqual(symmetric["check"],
                             "equal decoded results or no constant on either side within supplied limits")

    def test_function_mixed_inputs_replay_and_export(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new, emitted = (Path(directory) / name for name in ("old.uplc", "new.uplc", "check.lean"))
            # The functions differ on just one tuple. Reversing the two integers
            # or confusing a raw integer with Data prevents native confirmation.
            conditions = [
                "[[(builtin equalsInteger) a] (con integer 8)]",
                "b",
                "[[(builtin equalsByteString) c] (con bytestring #6869)]",
                '[[(builtin equalsString) d] (con string "🙂")]',
                "[[(builtin equalsData) e] (con data (I 7))]",
                "[[(builtin equalsInteger) f] (con integer -3)]",
                "[[(builtin equalsInteger) g] (con integer 4)]",
            ]
            for path, body in [(old, "(con integer 1)"), (new, "(con integer 2)")]:
                if path == new:
                    for condition in reversed(conditions):
                        body = (f"(force [[[(force (builtin ifThenElse)) {condition}] "
                                f"(delay {body})] (delay (con integer 1))])")
                for name in reversed("abcdefg"):
                    body = f"(lam {name} {body})"
                path.write_text(f"(program 1.1.0 {body})")
            signature = "natural,bool,bytestring,string,data,integer,integer"
            result = subprocess.run(
                [str(CLI), str(old), str(new), "--mode", "function", "--inputs", signature,
                 "--steps", "500", "--emit-lean", str(emitted), "--json"],
                cwd=ROOT, capture_output=True, text=True, timeout=60)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (1, "inequivalent"), report)
            self.assertTrue(report["counterexample"]["replayed"])
            self.assertEqual(report["counterexample"]["input"], [8, True, "#6869", "🙂", {"int": 7}, -3, 4])
            checked = subprocess.run(["lake", "env", "lean", str(emitted)], cwd=ROOT,
                                     capture_output=True, text=True, timeout=LEAN_PROOF_EXPORT_TIMEOUT)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_function_bytestring_domain_and_export(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new, emitted = (Path(directory) / name for name in ("old.uplc", "new.uplc", "check.lean"))
            old.write_text("(program 1.1.0 (lam x (con bool False)))")
            above_ff = "[[(builtin lessThanByteString) (con bytestring #ff)] x]"
            one_byte = "[[(builtin equalsInteger) [(builtin lengthOfByteString) x]] (con integer 1)]"
            # A longer string can exceed #ff, but a single byte cannot.
            for condition, code, verdict in [
                (above_ff, 1, "inequivalent"),
                (f"(force [[[(force (builtin ifThenElse)) {one_byte}] "
                 f"(delay {above_ff})] (delay (con bool False))])", 0, "equivalent"),
            ]:
                new.write_text(f"(program 1.1.0 (lam x {condition}))")
                result = subprocess.run(
                    [str(CLI), str(old), str(new), "--mode", "function", "--inputs", "bytestring",
                     "--steps", "100", "-j2", "--emit-lean", str(emitted), "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=60)
                report = json.loads(result.stdout)
                self.assertEqual((result.returncode, report["verdict"]), (code, verdict), report)
                if code:
                    witness = report["counterexample"]
                    self.assertTrue(witness["replayed"])
                    self.assertGreater(bytes.fromhex(witness["input"].removeprefix("#")), b"\xff")
            # An uninterpreted guard would admit a one-character string above U+00FF.
            checked = subprocess.run(["lake", "env", "lean", str(emitted)], cwd=ROOT,
                                     capture_output=True, text=True, timeout=LEAN_PROOF_EXPORT_TIMEOUT)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            self.assertIn("Valid", checked.stdout)

    def test_function_natural_domain(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new = Path(directory) / "old.uplc", Path(directory) / "new.uplc"
            old.write_text("(program 1.1.0 (lam n (con bool False)))")
            new.write_text("(program 1.1.0 (lam n [[(builtin lessThanInteger) n] (con integer 0)]))")
            for kind, code, verdict in [("natural", 0, "bounded_equivalent"),
                                        ("integer", 1, "bounded_inequivalent")]:
                result = subprocess.run(
                    [str(CLI), str(old), str(new), "--mode", "function", "--inputs", kind,
                     "--bounded", "--equivalence", "--steps", "100", "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=30)
                report = json.loads(result.stdout)
                self.assertEqual((result.returncode, report["verdict"]), (code, verdict), report)
                if code:
                    self.assertLess(report["counterexample"]["input"], 0)

    def test_bounded_function_inputs_and_direction(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new = Path(directory) / "old.uplc", Path(directory) / "new.uplc"
            for inputs, language, condition in [
                ("integer", "PlutusV1", "[[(builtin equalsInteger) n] (con integer 7)]"),
                ("data", "PlutusV3", "[[(builtin equalsData) n] (con data (I 7))]"),
            ]:
                # NEW produces an additional result exactly on the selected input.
                for path, arm in [(old, "(error)"), (new, "(con integer 2)")]:
                    body = (f"(force [[[(force (builtin ifThenElse)) {condition}] "
                            f"(delay {arm})] (delay (con integer 1))])")
                    path.write_text(f"(program 1.0.0 (lam n {body}))")
                for flags, code, verdict in [([], 0, "bounded_preserved"),
                                             (["--equivalence"], 1, "bounded_inequivalent")]:
                    with self.subTest(inputs=inputs, flags=flags):
                        result = subprocess.run(
                            [str(CLI), str(old), str(new), "--mode", "function", "--inputs", inputs,
                             "--language", language, "--bounded", "--steps", "100", *flags, "--json"],
                            cwd=ROOT, capture_output=True, text=True, timeout=30)
                        report = json.loads(result.stdout)
                        self.assertEqual((result.returncode, report["verdict"]), (code, verdict), report)
                        if code:
                            witness = report["counterexample"]
                            self.assertTrue(witness["replayed"])
                            value = witness["input"]
                            self.assertEqual(value, 7 if inputs == "integer" else {"int": 7})

    def test_compensating_edits_in_both_branches(self):
        def arm(x, y):
            # The second edit is still in the continuation when we reach the first.
            inner = f"[[(builtin addInteger) n] (con integer {x})]"
            return f"(delay [[(builtin addInteger) {inner}] (con integer {y})])"

        def script(yes, no):
            test = "[[(builtin equalsInteger) n] (con integer 7)]"
            body = f"(force [[[(force (builtin ifThenElse)) {test}] {yes}] {no}])"
            return f"(program 1.0.0 (lam n {body}))"

        with tempfile.TemporaryDirectory() as directory:
            old, new = Path(directory) / "old.uplc", Path(directory) / "new.uplc"
            old.write_text(script(arm(1, 2), arm(3, 4)))
            for y, verdict in [(1, "equivalent"), (5, "inequivalent")]:
                new.write_text(script(arm(2, y), arm(4, 3)))
                result = subprocess.run(
                    [str(CLI), str(old), str(new), "--mode", "function", "--steps", "100", "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=30)
                report = json.loads(result.stdout)
                self.assertEqual(report["verdict"], verdict, report)
                if y == 5:
                    self.assertEqual(report["counterexample"]["input"], 7)
                    self.assertTrue(report["counterexample"]["replayed"])

    def test_strict_and_budgeted_functions(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new = Path(directory) / "old.uplc", Path(directory) / "new.uplc"
            old.write_text("(program 1.0.0 (lam n (con integer 1)))")
            new.write_text("(program 1.0.0 (lam n (con integer 2)))")
            for flags, verdict in [([], "inequivalent"),
                                   (["--bounded", "--budget", "1000000", "10000"], "bounded_regression")]:
                result = subprocess.run(
                    [str(CLI), str(old), str(new), "--mode", "function", *flags, "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=30)
                self.assertEqual((result.returncode, json.loads(result.stdout)["verdict"]), (1, verdict))

    def test_budgeted_continuations(self):
        # All computations yield 2 in the same number of steps. For these
        # operands, +/- cost the same, * saves CPU, and / saves memory at
        # the expense of CPU. The continuation itself never terminates.
        def script(op, x, y, validator):
            value = f"[[(builtin {op}Integer) (con integer {x})] (con integer {y})]"
            body = f"[(lam k [(lam x [x x]) (lam x [x x])]) {value}]"
            if validator:
                test = f"[[(builtin equalsData) {data_at([1])}] (con data (I 9))]"
                body = (f"(force [[[(force (builtin ifThenElse)) {test}] "
                        f"(delay {body})] (delay (con unit ()))])")
            return f"(program 1.0.0 (lam c {body}))"

        add, sub, mul, div = ("add", 1, 1), ("subtract", 3, 1), ("multiply", 1, 2), ("divide", 4, 2)
        with tempfile.TemporaryDirectory() as directory:
            old, new = Path(directory) / "old.uplc", Path(directory) / "new.uplc"
            for a, b, mode, expected in [
                (add, sub, "function", "equivalent"),
                (add, mul, "function", "inconclusive"),
                (add, mul, "validator", "preserved"),
                (mul, add, "validator", "inconclusive"),
                (div, mul, "validator", "inconclusive"),
                (add, mul, "equivalence", "inconclusive"),
            ]:
                with self.subTest(old=a, new=b, mode=mode):
                    validator = mode != "function"
                    old.write_text(script(*a, validator))
                    new.write_text(script(*b, validator))
                    flags = (["--max-inputs", "1", "--max-outputs", "1", "--max-signers", "0"]
                             if validator else ["--mode", "function", "--inputs", "data"])
                    if mode == "equivalence":
                        flags.append("--equivalence")
                    result = subprocess.run(
                        [str(CLI), str(old), str(new), *flags, "--steps", "85",
                         "--budget", "100000000", "100000", "--json"],
                        cwd=ROOT, capture_output=True, text=True, timeout=60)
                    report = json.loads(result.stdout)
                    self.assertEqual(report["verdict"], expected, report)
                    self.assertEqual(result.returncode, 2 if expected == "inconclusive" else 0)
                    if expected == "preserved":
                        self.assertTrue(report["old_acceptance_witness"]["replayed"])
                    if mode == "equivalence":
                        self.assertEqual(report["queries"]["acceptance_preserved"], "valid")
                        self.assertEqual(report["queries"]["reverse_acceptance_preserved"], "falsified")

    def test_strict_discards_unreachable_edit(self):
        # The selected arm loops. The other arm differs but is never evaluated.
        loop = "[(lam x [x x]) (lam x [x x])]"
        def script(n):
            return (f"(lam c (force [[[(force (builtin ifThenElse)) (con bool True)] "
                    f"(delay {loop})] (delay (con integer {n}))]))")

        with tempfile.TemporaryDirectory() as directory:
            old, new = Path(directory) / "old.uplc", Path(directory) / "new.uplc"
            for i, path in enumerate([old, new]):
                path.write_text(f"(program 1.0.0 {script(i)})")
            for steps, expected in [(1, "inconclusive"), (40, "equivalent")]:
                result = subprocess.run(
                    [str(CLI), str(old), str(new), "--mode", "function", "--steps", str(steps), "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=30)
                self.assertEqual(json.loads(result.stdout)["verdict"], expected, result.stdout)

    def test_v2_spending_uses_projected_arguments(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new = Path(directory) / "old.uplc", Path(directory) / "new.uplc"
            for path, arm in [(old, "(con integer 0)"), (new, "(error)")]:
                path.write_text(
                    "(program 1.0.0 (lam d (lam r (lam c (force [[[(force (builtin ifThenElse)) "
                    "[[(builtin equalsData) r] (con data (I 11))]] "
                    f"(delay {arm})] (delay (con integer 1))])))))")
            for redeemer, code, verdict in [(11, 1, "bounded_regression"), (12, 0, "bounded_preserved")]:
                result = subprocess.run(
                    [str(CLI), str(old), str(new), "--language", "PlutusV2", "--bounded", "--steps", "100",
                     "--max-inputs", "1", "--max-outputs", "1", "--max-signers", "0",
                     "--datum", "7", "--redeemer", str(redeemer), "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=45)
                report = json.loads(result.stdout)
                self.assertEqual((result.returncode, report["verdict"]), (code, verdict), report)
                if code:
                    witness = report["counterexample"]
                    self.assertTrue(witness["replayed"])
                    self.assertTrue(witness["ledger_validity"]["valid"])
                    self.assertEqual(witness["arguments"]["old"][:2], [{"int": 7}, {"int": 11}])
                    self.assertEqual(witness["arguments"]["old"], witness["arguments"]["new"])

    def test_resolves_signer_list_per_transaction_shape(self):
        with tempfile.TemporaryDirectory() as directory:
            old, new = Path(directory) / "old.uplc", Path(directory) / "new.uplc"
            signers = f"[(builtin unListData) {data_at([0, 8])}]"
            for path, arm in [(old, "(con unit ())"), (new, "(error)")]:
                path.write_text("(program 1.1.0 (lam c (force "
                    f"[[[(force (force (builtin chooseList))) {signers}] "
                    f"(delay (con unit ()))] (delay {arm})])))")
            result = subprocess.run(
                [str(CLI), str(old), str(new), "--bounded", "--steps", "1000",
                 "--max-inputs", "1", "--max-outputs", "1", "--max-signers", "1",
                 "--max-earlier-spending-redeemers", "1", "--skip-old-rejected", "--json"],
                cwd=ROOT, capture_output=True, text=True, timeout=40)
            report = json.loads(result.stdout)
            self.assertEqual((result.returncode, report["verdict"]), (1, "bounded_regression"), report)
            self.assertTrue(report["counterexample"]["replayed"])
            signers = report["counterexample"]["input"]["fields"][0]["fields"][8]["list"]
            self.assertEqual(len(signers), 1)

    def test_fixed_datum_restricts_queries_replay_and_export(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            old, new, emitted = (directory / name for name in
                                  ["old.uplc", "new.uplc", "fixed.lean"])
            old.write_text("(program 1.1.0 (lam c (con unit ())))")
            new.write_text("(program 1.1.0 " + reject_data_at([2, 1, 0], "I 7") + ")")
            for datum, code, verdict in [(7, 1, "bounded_regression"),
                                          (8, 0, "bounded_preserved")]:
                result = subprocess.run(
                    [str(CLI), str(old), str(new), "--bounded", "--steps", "1000",
                     "--max-inputs", "1", "--max-outputs", "1", "--max-signers", "1",
                     "--datum", f"I {datum}", "--timeout", "10", "--wall-timeout", "30",
                     "--emit-lean", str(emitted), "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=40)
                report = json.loads(result.stdout)
                self.assertEqual(result.returncode, code, report)
                self.assertEqual(report["verdict"], verdict, report)
                self.assertEqual(report["fixed_datum"], {"int": datum})
                if datum == 7:
                    witness = report["counterexample"]
                    self.assertTrue(witness["replayed"])
                    self.assertEqual(witness["input"]["fields"][2]["fields"][1]
                                     ["fields"][0], {"int": 7})
                self.assertIn("valid_context_datum%", emitted.read_text())
            checked = subprocess.run(
                ["lake", "env", "lean", str(emitted)], cwd=ROOT,
                capture_output=True, text=True, timeout=LEAN_PROOF_EXPORT_TIMEOUT)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            for flags in [["--datum", "I bogus"], ["--datum"],
                          ["--mode", "function", "--datum", "I 7"]]:
                result = subprocess.run([str(CLI), str(old), str(new), "--bounded",
                                         *flags, "--json"], cwd=ROOT,
                                        capture_output=True, text=True, timeout=10)
                self.assertEqual(result.returncode, 3, result.stdout)

    def test_fixed_redeemer_restricts_queries_replay_and_export(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            old, new = directory / "old.uplc", directory / "new.uplc"
            old.write_text("(program 1.1.0 (lam c (con unit ())))")
            datum_matches = f"[[(builtin equalsData) {data_at([2, 1, 0])}] (con data (I 7))]"
            redeemer_matches = f"[[(builtin equalsData) {data_at([1])}] (con data (I 11))]"
            condition = (f"[[[(force (builtin ifThenElse)) {datum_matches}] "
                         f"{redeemer_matches}] (con bool False)]")
            new.write_text("(program 1.1.0 " + reject_if(condition) + ")")
            cases = [(None, 11, 1, "bounded_regression"),
                     (None, 12, 0, "bounded_preserved"),
                     (8, 11, 0, "bounded_preserved")]
            for index, (datum, redeemer, code, verdict) in enumerate(cases):
                emitted = directory / f"fixed-{index}.lean"
                flags = [] if datum is None else ["--datum", f"I {datum}"]
                result = subprocess.run(
                    [str(CLI), str(old), str(new), "--bounded", "--steps", "1000",
                     "--max-inputs", "1", "--max-outputs", "1", "--max-signers", "1",
                     "--redeemer", f"I {redeemer}", *flags, "--timeout", "10",
                     "--wall-timeout", "30", "--emit-lean", str(emitted), "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=40)
                report = json.loads(result.stdout)
                self.assertEqual(result.returncode, code, report)
                self.assertEqual(report["verdict"], verdict, report)
                self.assertEqual(report["fixed_redeemer"], {"int": redeemer})
                if datum is not None:
                    self.assertEqual(report["fixed_datum"], {"int": datum})
                if code == 1:
                    witness = report["counterexample"]
                    self.assertTrue(witness["replayed"])
                    self.assertEqual(witness["input"]["fields"][1], {"int": redeemer})
                    self.assertEqual(witness["input"]["fields"][2]["fields"][1]
                                     ["fields"][0], {"int": 7})
                self.assertIn("valid_context_fixed%" if datum is not None else
                              "valid_context_redeemer%", emitted.read_text())
                checked = subprocess.run(
                    ["lake", "env", "lean", str(emitted)], cwd=ROOT,
                    capture_output=True, text=True, timeout=LEAN_PROOF_EXPORT_TIMEOUT)
                self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
            for flags in [["--redeemer", "I bogus"], ["--redeemer"],
                          ["--mode", "function", "--redeemer", "I 11"]]:
                result = subprocess.run([str(CLI), str(old), str(new), "--bounded",
                                         *flags, "--json"], cwd=ROOT,
                                        capture_output=True, text=True, timeout=10)
                self.assertEqual(result.returncode, 3, result.stdout)

    def test_data_arguments_reach_report(self):
        with tempfile.TemporaryDirectory() as directory:
            script = Path(directory) / "unit.uplc"
            script.write_text("(program 1.1.0 (lam c (con unit ())))")
            cases = [("B#AB", "(I 42)", {"bytes": "ab"}, {"int": 42}),
                     ("List[I 0]", "Map[]", {"list": [{"int": 0}]}, {"map": []}),
                     ("42", "-7", {"int": 42}, {"int": -7})]
            for datum, redeemer, expected_datum, expected_redeemer in cases:
                result = subprocess.run(
                    [str(CLI), str(script), str(script), "--bounded", "--steps", "100",
                     "--max-inputs", "1", "--max-outputs", "1", "--max-signers", "0",
                     "--datum", datum, "--redeemer", redeemer, "--json"],
                    cwd=ROOT, capture_output=True, text=True, timeout=30)
                report = json.loads(result.stdout)
                self.assertEqual(result.returncode, 0, report)
                self.assertEqual(report["fixed_datum"], expected_datum)
                self.assertEqual(report["fixed_redeemer"], expected_redeemer)

    def test_mixed_language_lean_export(self):
        with tempfile.TemporaryDirectory() as directory:
            old = Path(directory) / "v2.uplc"
            new = Path(directory) / "v3.uplc"
            emitted = Path(directory) / "comparison.lean"
            old.write_text("(program 1.0.0 (lam datum (lam redeemer (lam ctx (con unit ())))))")
            new.write_text("(program 1.1.0 (lam ctx (con unit ())))")
            result = subprocess.run(
                [str(CLI), str(old), str(new), "--language-old", "PlutusV2", "--language-new", "PlutusV3",
                 "--bounded", "--steps", "300", "--max-inputs", "1", "--max-outputs", "1",
                 "--max-signers", "0", "--emit-lean", str(emitted), "--json"],
                cwd=ROOT, capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            source = emitted.read_text()
            self.assertIn("#import_uplc UplcEquivExport.old PlutusV2", source)
            self.assertIn("#import_uplc UplcEquivExport.new PlutusV3", source)
            self.assertIn("shared_context%", source)
            checked = subprocess.run(
                ["lake", "env", "lean", str(emitted)], cwd=ROOT,
                capture_output=True, text=True, timeout=LEAN_PROOF_EXPORT_TIMEOUT)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_converter_names_do_not_collide_with_lean_export(self):
        with tempfile.TemporaryDirectory() as directory:
            directory = Path(directory)
            module = directory / "ConversionNameCollision₂.lean"
            olean = module.with_suffix(".olean")
            keyword_module = directory / "import.lean"
            keyword_module.write_text(f"import {module.stem}\n")
            sources = directory / "src"
            sources.mkdir()
            helper = sources / "ConversionNameCollisionHelpers.lean"
            helper_olean = directory / helper.with_suffix(".olean").name
            helper.write_text(
                "import Equivalence.Context\n"
                "def helperConverter : Equivalence.Context.Converter := id\n"
            )
            module.write_text(
                f"import {helper.stem}\n"
                "def old : Equivalence.Context.Converter := helperConverter\n"
                "def new : Nat := 0\n"
                "def v₂ToV₃!? : Equivalence.Context.Converter := old\n"
                "namespace UplcEquivExport\n"
                "def old : Nat := 1\n"
                "end UplcEquivExport\n"
            )
            env = dict(os.environ)
            env["LEAN_PATH"] = os.pathsep.join(filter(None, (str(directory), env.get("LEAN_PATH"))))
            env["LEAN_SRC_PATH"] = os.pathsep.join(filter(None, (str(sources), env.get("LEAN_SRC_PATH"))))
            for source, output in ((helper, helper_olean), (module, olean),
                                   (keyword_module, keyword_module.with_suffix(".olean"))):
                compiled = subprocess.run(
                    ["lake", "env", "lean", f"--root={source.parent}", "-o", str(output),
                     str(source)], cwd=ROOT, env=env, capture_output=True, text=True, timeout=30)
                self.assertEqual(compiled.returncode, 0, compiled.stdout + compiled.stderr)
            old = directory / "v2.uplc"
            new = directory / "v3.uplc"
            emitted = directory / "comparison.lean"
            old.write_text("(program 1.0.0 (lam datum (lam redeemer (lam ctx (con unit ())))))")
            new.write_text("(program 1.1.0 (lam ctx (con unit ())))")
            args = [str(CLI), str(old), str(new), "--language-old", "PlutusV2",
                    "--bounded", "--steps", "300", "--max-inputs", "1", "--max-outputs", "0",
                    "--max-signers", "0", "--json"]
            originals = {path: path.read_bytes() for path in (olean, helper_olean, module, helper)}
            symlink = directory / "converter-link.lean"
            symlink.symlink_to(olean)
            for output in (olean, symlink, helper_olean, module, helper):
                with self.subTest(output=output.name):
                    result = subprocess.run(
                        [*args, "--map-context-new", module.stem, "v₂ToV₃!?", "--emit-lean", str(output)],
                        cwd=ROOT, env=env, capture_output=True, text=True, timeout=30)
                    report = json.loads(result.stdout)
                    self.assertEqual((result.returncode, report["verdict"]), (3, "error"), report)
                    self.assertIn("--emit-lean would overwrite a Lean module input",
                                  report["explanation"])
                    for path, original in originals.items():
                        self.assertEqual(path.read_bytes(), original)
                    self.assertTrue(symlink.is_symlink())
            emitted.write_text("-- Previous export\n")
            for module_name in (f"«{module.stem}»", "«import»"):
                with self.subTest(module=module_name):
                    result = subprocess.run(
                        [*args, "--map-context-new", module_name, "v₂ToV₃!?", "--emit-lean", str(emitted)],
                        cwd=ROOT, env=env, capture_output=True, text=True, timeout=60)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertEqual(json.loads(result.stdout)["verdict"], "bounded_preserved", result.stdout)
                    source = emitted.read_text()
                    self.assertIn(f"\nimport {module_name}\n", source)
                    self.assertIn("\n#blaster ", source)
                    checked = subprocess.run(["lake", "env", "lean", str(emitted)], cwd=ROOT, env=env,
                                             capture_output=True, text=True, timeout=60)
                    self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_v2_spending_lean_export(self):
        with tempfile.TemporaryDirectory() as directory:
            script = Path(directory) / "v2.uplc"
            emitted = Path(directory) / "comparison.lean"
            script.write_text("(program 1.0.0 (lam datum (lam redeemer (lam ctx (con integer 0)))))")
            result = subprocess.run(
                [str(CLI), str(script), str(script), "--language", "PlutusV2", "--bounded",
                 "--max-inputs", "1", "--max-outputs", "0", "--max-signers", "0",
                 "--emit-lean", str(emitted), "--json"],
                cwd=ROOT, capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            source = emitted.read_text()
            self.assertIn("#import_uplc UplcEquivExport.old PlutusV2", source)
            self.assertIn("#import_uplc UplcEquivExport.new PlutusV2", source)
            query = source.partition("\n#blaster ")[2].split("\n\n", 1)[0]
            self.assertIn("Context.validV2SpendingArguments args = true", query)
            checked = subprocess.run(["lake", "env", "lean", str(emitted)], cwd=ROOT,
                                     capture_output=True, text=True, timeout=30)
            self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

    def test_minting_and_withdrawal_exports_and_blueprint_purpose(self):
        with tempfile.TemporaryDirectory() as directory:
            old = Path(directory) / "v2.uplc"
            new = Path(directory) / "v3.uplc"
            emitted = Path(directory) / "comparison.lean"
            old.write_text("(program 1.0.0 (lam redeemer (lam ctx (con unit ()))))")
            new.write_text("(program 1.1.0 (lam ctx (con unit ())))")
            blueprint = Path(directory) / "plutus.json"
            script = ROOT / "equivalence/examples/fibonacci/Plinth_1.67.0.0_Unisay.cbor_hex"
            blueprint.write_text(json.dumps({
                "preamble": {"title": "Example", "version": "1.0.0", "plutusVersion": "v3"},
                "validators": [{
                    "title": "spending-example", "compiledCode": script.read_text().strip(),
                    "redeemer": {"purpose": "spend", "schema": {"dataType": "integer"}},
                }],
            }))
            for purpose, syntax in (("mint", "minting_context%"), ("withdraw", "withdrawal_context%")):
                with self.subTest(purpose=purpose):
                    args = [str(CLI), str(old), "--purpose", purpose, "--language-old", "PlutusV2", "--bounded",
                            "--max-inputs", "1", "--max-outputs", "0", "--max-signers", "0", "--redeemer", "1", "--json"]
                    result = subprocess.run([*args, str(new), "--emit-lean", str(emitted)], cwd=ROOT,
                                            capture_output=True, text=True, timeout=30)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertIn(f"{syntax} 1 0 0 fixed_redeemer", emitted.read_text())
                    checked = subprocess.run(
                        ["lake", "env", "lean", str(emitted)], cwd=ROOT,
                        capture_output=True, text=True, timeout=LEAN_PROOF_EXPORT_TIMEOUT)
                    self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)

                    result = subprocess.run([*args, str(blueprint)], cwd=ROOT,
                                            capture_output=True, text=True, timeout=10)
                    self.assertEqual(result.returncode, 3, result.stdout + result.stderr)
                    self.assertIn(f"does not declare purpose '{purpose}'", json.loads(result.stdout)["explanation"])

    def test_blueprint_purpose_uses_selected_compiled_entry(self):
        fixture = ROOT / "equivalence/examples/fibonacci/Plinth_1.67.0.0_Unisay.cbor_hex"
        with tempfile.TemporaryDirectory() as directory:
            blueprint = Path(directory) / "plutus.json"
            for documented, compiled in (("spend", "mint"), ("mint", "spend")):
                with self.subTest(documented=documented, compiled=compiled):
                    entry = {"title": "shared-title", "redeemer": {
                        "purpose": documented, "schema": {"dataType": "integer"},
                    }}
                    blueprint.write_text(json.dumps({
                        "preamble": {"title": "Example", "version": "1.0.0", "plutusVersion": "v3"},
                        "validators": [entry, {
                            **entry,
                            "compiledCode": fixture.read_text().strip(),
                            "redeemer": {**entry["redeemer"], "purpose": compiled},
                        }],
                    }))
                    result = subprocess.run(
                        [str(CLI), str(blueprint), str(blueprint), "--purpose", "mint",
                         "--bounded", "--max-inputs", "0", "--json"],
                        cwd=ROOT, capture_output=True, text=True, timeout=10)
                    report = json.loads(result.stdout)
                    if compiled == "mint":
                        self.assertEqual(result.returncode, 2, report)
                        self.assertEqual(report["domain_status"], "unestablished")
                    else:
                        self.assertEqual(result.returncode, 3, report)
                        self.assertIn("does not declare purpose 'mint'", report["explanation"])

    def test_fixed_datum_and_redeemer_find_escrow_price(self):
        examples = ROOT / "equivalence/examples/two_party_escrow_old"
        result = subprocess.run(
            [str(CLI), str(examples / "Scalus_0.18.2_Unisay.cbor_hex"),
             str(examples / "Plinth_1.67.0.0_Unisay.cbor_hex"),
             "--datum", "Constr 0 [Constr 0 [], I 1000000]", "--redeemer", "1",
             "--bounded", "--steps", "5000", "--max-inputs", "1",
             "--max-outputs", "1", "--max-signers", "1",
             "--timeout", "20", "--wall-timeout", "60", "--json"],
            cwd=ROOT, capture_output=True, text=True, timeout=70)
        report = json.loads(result.stdout)
        self.assertEqual(result.returncode, 1, report)
        self.assertEqual(report["verdict"], "bounded_regression", report)
        witness = report["counterexample"]
        self.assertTrue(witness["replayed"])
        self.assertTrue(witness["ledger_validity"]["valid"])
        self.assertTrue(witness["old"]["accepts"])
        self.assertFalse(witness["new"]["accepts"])
        tx = witness["input"]["fields"][0]["fields"]
        output_ada = tx[2]["list"][0]["fields"][1]["map"][0]["v"]["map"][0]["v"]
        self.assertEqual(output_ada, {"int": 75000000})

    def dispatch_case(self, old_term, new_term, *flags, bounded=True, solver_timeout=5, wall_timeout=60):
        with tempfile.TemporaryDirectory() as directory:
            old, new = (Path(directory) / name for name in ["old.uplc", "new.uplc"])
            bounds = ["--bounded"] if bounded else []
            limits = [] if "function" in flags else ["--max-inputs", "1", "--max-outputs", "1", "--max-signers", "1"]
            old.write_text("(program 1.1.0 " + old_term + ")")
            new.write_text("(program 1.1.0 " + new_term + ")")
            result = subprocess.run(
                [str(CLI), str(old), str(new), "--split-dispatch", *bounds, "--steps", "1000", *limits,
                 "--timeout", str(solver_timeout), "--wall-timeout", str(wall_timeout),
                 *flags, "--json"],
                cwd=ROOT, capture_output=True, text=True, timeout=wall_timeout + 10)
            return result, json.loads(result.stdout)

    def test_dispatch_v2_spending(self):
        new = "(lam d (lam r " + reject_if("[[(builtin equalsData) r] (con data (I 11))]") + "))"
        flags = ["--language", "PlutusV2", "--datum", "7"]
        result, report = self.dispatch_case("(lam d (lam r (lam c (con unit ()))))", new, *flags)
        self.assertEqual(result.returncode, 1, report)
        self.assertTrue(report["dispatch"]["winning_case"]["native_probe"])
        witness = report["counterexample"]
        self.assertTrue(witness["ledger_validity"]["valid"])
        self.assertEqual(witness["arguments"]["old"][:2], [{"int": 7}, {"int": 11}])
        result, report = self.dispatch_case(new, f"[(lam f f) {new}]", *flags, "--verbose", "--equivalence")
        self.assertEqual(result.returncode, 0, report)
        self.assertEqual(report["dispatch"]["proof_fallback"], "not needed")
        self.assertTrue(report["dispatch"]["cases"][-1]["catch_all"])
        self.assertIn("dispatch_search_0_no_acceptance_regression", result.stderr)
        self.assertIn("dispatch_proof_0_acceptance_preserved", result.stderr)

    def test_dispatch_function_data(self):
        flags = ["--mode", "function", "--inputs", "data"]
        old = reject_if("[[(builtin equalsData) c] (con data (I 7))]")
        new = "(lam c (con unit ()))"
        for bounded, extra in [(False, []), (True, ["--equivalence"])]:
            result, report = self.dispatch_case(old, new, *flags, *extra, bounded=bounded)
            self.assertEqual(result.returncode, 1, report)
            winner = report["dispatch"]["winning_case"]
            self.assertIn("input", winner)
            self.assertNotIn("redeemer", winner)
            self.assertEqual(report["counterexample"]["input"], {"int": 7})
        for bounded, other in [(True, new), (False, f"[(lam f f) {old}]")]:
            result, report = self.dispatch_case(old, other, *flags, bounded=bounded)
            self.assertEqual(result.returncode, 0, report)
            dispatch = report["dispatch"]
            self.assertTrue(dispatch["cases"][-1]["catch_all"])
            self.assertEqual(dispatch["proof_fallback"], "not needed")

    def test_dispatch_function_diagnostics_keep_search_and_proof(self):
        # Both phases ask Z3 to prove that an integer square is nonnegative.
        # Two workers make successful queries appear in the diagnostics too.
        old = "(lam c [(lam n (con bool True)) [(builtin unIData) c]])"
        square = "[[(builtin multiplyInteger) n] n]"
        test = f"[[(builtin lessThanEqualsInteger) (con integer 0)] {square}]"
        new = f"(lam c [(lam n {test}) [(builtin unIData) c]])"
        result, report = self.dispatch_case(
            old, new, "--verbose", "--mode", "function", "--inputs", "data", "-j2", bounded=False)
        self.assertEqual((result.returncode, report["verdict"]), (0, "equivalent"), report)
        for case in ["search_0", "proof_0", "proof_catch_all"]:
            name = f"dispatch_{case}_function_equivalent"
            self.assertIn(name, result.stderr)
            self.assertEqual(report["query_diagnostics"][name]["status"], "valid")

    def test_dispatch_function_replay_stays_in_case(self):
        # Both agree at I 7. A fallback to zero would falsely credit that case.
        old = "(lam c (con integer 1))"
        new = ("(lam c [[[(force (builtin ifThenElse)) [[(builtin equalsData) c] (con data (I 7))]] "
               "(con integer 1)] (con integer 2)])")
        result, report = self.dispatch_case(old, new, "--mode", "function", "--inputs", "data")
        self.assertEqual(result.returncode, 1, report)
        dispatch = report["dispatch"]
        cases = dispatch.get("search_cases", dispatch["cases"])
        literal = next(case for case in cases if case["input"] == "(I 7)")
        self.assertNotIn("native_falsified", literal["queries"].values())
        self.assertIn("input ≠ (I 7)", dispatch["winning_case"]["exclusions"])
        self.assertEqual(report["counterexample"]["input"], {"int": 0})

    def test_dispatch_symbolic_data_field(self):
        def script(arm):
            n = f"[(builtin unIData) {data_at([0])}]"
            test = f"[[(builtin lessThanInteger) (con integer 10)] {n}]"
            return (f"(lam c [[[(force (builtin ifThenElse)) {test}] "
                    f"(con integer {arm})] (con integer 1)])")

        result, report = self.dispatch_case(script(2), script(3), "--mode", "function", "--inputs", "data")
        self.assertEqual(result.returncode, 1, report)
        self.assertFalse(report["dispatch"].get("exhaustive", False))
        self.assertTrue(report["dispatch"]["winning_case"]["replayed"])
        self.assertGreater(report["counterexample"]["input"]["fields"][0]["int"], 10)

    def test_dispatch_case_deadline_reaps_solver_and_recovers(self):
        for jobs, mode, seeded in [(1, 'block', 'real'), (1, 'block-model', 'block-model'),
                                    (2, 'block-model', 'block-model')]:
            with self.subTest(jobs=jobs, mode=mode), portfolio_z3(mode, seeded) as (env, directory):
                result = subprocess.run(
                    ["lake", "env", "lean", "equivalence/test_fixtures/dispatch_deadline.lean"],
                    cwd=ROOT, env={**env, 'UPLC_TEST_SOLVER_JOBS': str(jobs)},
                    capture_output=True, text=True, timeout=20)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("dispatch deadline recovered", result.stdout)
                if mode == 'block-model':
                    self.assertGreaterEqual(len(list(directory.glob('*.model'))), 1)
                self.assert_portfolio_stopped(directory, jobs + 1)

    def test_dispatch_catch_all_keeps_unlisted_values(self):
        redeemer = f"[(builtin unIData) {data_at([1])}]"
        first = f"[[(builtin equalsInteger) {redeemer}] (con integer 1)]"
        second = f"[[(builtin equalsInteger) {redeemer}] (con integer 2)]"
        condition = f"[[[(force (builtin ifThenElse)) {first}] (con bool True)] {second}]"
        result, report = self.dispatch_case(
            reject_if(condition), "(lam c (error))", "--dispatch-cases", "2",
            "--dispatch-timeout", "40", "-j2", solver_timeout=60, wall_timeout=180)
        self.assertEqual(result.returncode, 1, report)
        self.assertEqual(report["verdict"], "bounded_regression", report)
        dispatch = report["dispatch"]
        self.assertTrue(dispatch["discovery_limited"])
        self.assertEqual(len(dispatch["cases"]), 3)
        self.assertTrue(dispatch["cases"][-1]["catch_all"])
        self.assertNotEqual(dispatch["cases"][-1]["queries"]["acceptance_preserved"], "valid")
        if dispatch["winning_case"] is not None:
            self.assertTrue(dispatch["winning_case"]["catch_all"])
        else:
            self.assertEqual(dispatch["proof_fallback"], "original full domain")
        witness = report["counterexample"]
        self.assertTrue(witness["replayed"])
        self.assertNotIn(witness["input"]["fields"][1], [{"int": 1}, {"int": 2}])

    def test_dispatch_catch_all_covers_other_data_kinds_and_reverse_direction(self):
        integer = f"[(builtin unIData) {data_at([1])}]"
        condition = f"[[(builtin equalsInteger) {integer}] (con integer 1)]"
        old = f"(lam c [[[(force (builtin ifThenElse)) {condition}] (con unit ())] (con unit ())])"
        result, report = self.dispatch_case(old, "(lam c (con unit ()))", "--equivalence")
        # All discovered integer cases agree. That cannot establish equivalence
        # for the remaining Data kinds, even if the full query times out.
        self.assertIn(result.returncode, [1, 2], report)
        self.assertIn(report["verdict"], ["bounded_inequivalent", "inconclusive"], report)
        self.assertTrue(report["dispatch"]["exhaustive"])
        if result.returncode == 2:
            self.assertEqual(report["dispatch"]["proof_fallback"], "original full domain")
        if result.returncode == 1:
            witness = report["counterexample"]
            self.assertTrue(witness["replayed"])
            self.assertEqual(witness["direction"], "new_to_old")
            self.assertNotIn("int", witness["input"]["fields"][1])
        else:
            self.assertEqual(report["queries"]["reverse_no_acceptance_regression"], "undetermined")

    def test_dispatch_proves_both_directions_including_capped_remainder(self):
        old = reject_data_at([1], "I 0")
        # The extra identity application changes the program without changing acceptance.
        body = old[len("(lam c "):-1]
        new = f"(lam c [(lam value value) {body}])"
        result, report = self.dispatch_case(old, new, "--verbose", "--equivalence", "--dispatch-cases", "1")
        self.assertEqual(result.returncode, 0, report)
        self.assertEqual(report["verdict"], "bounded_equivalent", report)
        dispatch = report["dispatch"]
        self.assertTrue(dispatch["discovery_limited"])
        self.assertTrue(dispatch["exhaustive"])
        self.assertEqual(dispatch["partition_cases"], 2)
        self.assertTrue(dispatch["cases"][-1]["catch_all"])
        self.assertEqual(dispatch["proved_queries"],
                         ["acceptance_preserved", "reverse_acceptance_preserved"])
        self.assertEqual(dispatch["proof_fallback"], "not needed")
        self.assertIn("Using dispatch evidence [acceptance_preserved]", result.stderr)
        self.assertIn("Using dispatch evidence [reverse_acceptance_preserved]", result.stderr)

    def test_dispatch_proof_retains_nondefault_acceptance_witness(self):
        condition = f"[[(builtin equalsData) {data_at([1])}] (con data (I 1))]"
        old = (f"(lam c (force [[[(force (builtin ifThenElse)) {condition}] "
               "(delay (con unit ()))] (delay (error))]))")
        body = old[len("(lam c "):-1]
        new = f"(lam c [(lam value value) {body}])"
        for flags in [(), ("--skip-old-rejected",)]:
            with self.subTest(flags=flags):
                result, report = self.dispatch_case(old, new, "--verbose", "--equivalence", *flags)
                self.assertEqual(result.returncode, 0, report)
                self.assertEqual(report["verdict"], "bounded_equivalent", report)
                self.assertEqual(report["old_acceptance_status"], "accepted")
                self.assertEqual(report["old_acceptance_witness"]["input"]["fields"][1], {"int": 1})
                self.assertEqual(report["dispatch"]["proof_fallback"], "not needed")
                if flags:
                    self.assertNotIn("old_rejected", report["queries"])
                else:
                    self.assertIn("Using dispatch evidence [old_rejected]", result.stderr)

    def test_dispatch_unknown_does_not_establish_equivalence(self):
        integer = f"[(builtin unIData) {data_at([1])}]"
        square = f"[[(builtin multiplyInteger) {integer}] {integer}]"
        old = reject_if(f"[[(builtin equalsInteger) {square}] {integer}]")
        zero = f"[[(builtin equalsInteger) {integer}] (con integer 0)]"
        one = f"[[(builtin equalsInteger) {integer}] (con integer 1)]"
        new = reject_if(f"[[[(force (builtin ifThenElse)) {zero}] (con bool True)] {one}]")
        with fake_z3("incomplete") as env, tempfile.TemporaryDirectory() as directory:
            left, right = (Path(directory) / name for name in ["old.uplc", "new.uplc"])
            left.write_text(f"(program 1.1.0 {old})")
            right.write_text(f"(program 1.1.0 {new})")
            result = subprocess.run(
                [str(CLI), str(left), str(right), "--split-dispatch", "--equivalence", "--bounded",
                 "--steps", "1000", "--dispatch-cases", "1", "--dispatch-timeout", "2",
                 "--max-inputs", "1", "--max-outputs", "1", "--max-signers", "1",
                 "--timeout", "2", "--wall-timeout", "30", "--json"],
                cwd=ROOT, env=env, capture_output=True, text=True, timeout=40)
        report = json.loads(result.stdout)
        self.assertEqual(result.returncode, 2, report)
        self.assertEqual(report["verdict"], "inconclusive", report)
        self.assertNotIn("reverse_acceptance_preserved", report["dispatch"]["proved_queries"])
        self.assertEqual(report["queries"]["reverse_acceptance_preserved"], "undetermined")
        self.assertTrue(any("undetermined" in case["queries"].values() or
                            "case_timeout" in case["queries"].values()
                            for case in report["dispatch"]["cases"]))
        self.assertEqual(report["dispatch"]["proof_fallback"], "original full domain")

    def test_dispatch_merges_compiler_traces_and_shares_literal_selectors(self):
        result, report = self.dispatch_case(reject_data_at([1], "I 0"), reject_data_at([1], "I 1"))
        self.assertEqual(result.returncode, 1, report)
        dispatch = report["dispatch"]
        self.assertEqual(dispatch["discovered_cases"], 3)  # 0, 1 and all other Data
        self.assertFalse(dispatch["discovery_limited"])
        self.assertEqual(dispatch["discovery_limits"], [])
        self.assertEqual(dispatch["winning_case"]["exclusions"], [])
        witness = report["counterexample"]
        self.assertTrue(witness["replayed"])
        self.assertEqual(witness["input"]["fields"][1], {"int": 1})

    def test_dispatch_solver_respects_else_exclusion(self):
        integer = f"[(builtin unIData) {data_at([1])}]"
        is_zero = f"[[(builtin equalsInteger) {integer}] (con integer 0)]"
        new = (f"(lam c (force [[[(force (builtin ifThenElse)) {is_zero}] "
               "(delay (con unit ()))] (delay (error))]))")
        result, report = self.dispatch_case("(lam c (con unit ()))", new)
        self.assertEqual(result.returncode, 1, report)
        winner = report["dispatch"]["winning_case"]
        self.assertIsNotNone(winner)
        self.assertIn("redeemer ≠ (I 0)", winner["exclusions"])
        self.assertFalse(winner.get("native_probe", False))
        witness = report["counterexample"]
        self.assertTrue(witness["replayed"])
        self.assertTrue(witness["ledger_validity"]["valid"])
        self.assertNotEqual(witness["input"]["fields"][1], {"int": 0})

    def test_dispatch_keeps_datum_and_payload_with_their_redeemer(self):
        def branch(condition, yes, no):
            return f"(force [[[(force (builtin ifThenElse)) {condition}] (delay {yes})] (delay {no})])"

        def datum_is(value):
            return branch(f"[[(builtin equalsData) {data_at([2, 1, 0])}] (con data ({value}))]",
                          "(con unit ())", "(error)")

        redeemer = data_at([1])
        tag = f"[(force (force (builtin fstPair))) [(builtin unConstrData) {redeemer}]]"
        fields = f"[(force (force (builtin sndPair))) [(builtin unConstrData) {redeemer}]]"
        payload = f"[(builtin unBData) [(force (builtin headList)) {fields}]]"
        is_zero = f"[[(builtin equalsInteger) {tag}] (con integer 0)]"
        is_one = f"[[(builtin equalsInteger) {tag}] (con integer 1)]"
        first = f"[(lam ignored {datum_is('I 10')}) {payload}]"
        old = f"(lam c {branch(is_zero, first, branch(is_one, datum_is('B #62'), '(error)'))})"
        result, report = self.dispatch_case(old, reject_if(is_one), "--dispatch-cases", "2")
        self.assertEqual(result.returncode, 1, report)
        winner = report["dispatch"]["winning_case"]
        self.assertIsNotNone(winner)
        self.assertEqual(winner["redeemer"], "Constr 1 []")
        self.assertEqual(winner["exclusions"], [])
        witness = report["counterexample"]
        self.assertTrue(witness["replayed"])
        self.assertTrue(witness["ledger_validity"]["valid"])
        self.assertEqual(witness["input"]["fields"][1], {"constructor": 1, "fields": []})
        self.assertEqual(witness["input"]["fields"][2]["fields"][1]["fields"][0], {"bytes": "62"})

    def test_dispatch_handles_map_datum_and_string_redeemer(self):
        datum = f"[[(builtin equalsData) {data_at([2, 1, 0])}] (con data (Map [(I 1, I 2)]))]"
        text = f"[(builtin decodeUtf8) [(builtin unBData) {data_at([1])}]]"
        redeemer = f'[[(builtin equalsString) {text}] (con string "go")]'
        condition = f"[[[(force (builtin ifThenElse)) {datum}] {redeemer}] (con bool False)]"
        # reject_if is inverted here so OLD accepts exactly this dispatch case.
        old = ("(lam c (force [[[(force (builtin ifThenElse)) " + condition +
               "] (delay (con unit ()))] (delay (error))]))")
        result, report = self.dispatch_case(old, "(lam c (error))")
        self.assertEqual(result.returncode, 1, report)
        self.assertIsNotNone(report["dispatch"]["winning_case"])
        witness = report["counterexample"]
        self.assertTrue(witness["replayed"])
        self.assertTrue(witness["ledger_validity"]["valid"])
        self.assertEqual(witness["input"]["fields"][1], {"bytes": "676f"})
        self.assertEqual(witness["input"]["fields"][2]["fields"][1]["fields"][0],
                         {"map": [{"k": {"int": 1}, "v": {"int": 2}}]})

    def test_dispatch_continuing_output_miss_keeps_other_transactions(self):
        # Both validators decode an integer datum field. Only a transaction
        # without signers can distinguish them, outside the continuing probe.
        value = f"[(builtin unIData) {data_at([2, 1, 0, 0])}]"
        signers = f"[(builtin unListData) {data_at([0, 8])}]"
        positive = "[[(builtin lessThanInteger) (con integer 0)] n]"
        empty = f"[(force (builtin nullList)) {signers}]"
        condition = f"[[[(force (builtin ifThenElse)) {positive}] {empty}] (con bool False)]"
        new_arm = f"(force [[[(force (builtin ifThenElse)) {condition}] (delay (error))] (delay (con unit ()))])"
        old = f"(lam c [(lam n (con unit ())) {value}])"
        # Different root nodes must still allow the continuing-output probe.
        new = f"[(lam f f) (lam c [(lam n {new_arm}) {value}])]"
        result, report = self.dispatch_case(old, new, "--dispatch-cases", "1",
                                            "--dispatch-timeout", "30", solver_timeout=30)
        self.assertEqual((result.returncode, report["verdict"]), (1, "bounded_regression"), report)
        winner = report["dispatch"]["winning_case"]
        self.assertEqual(winner["queries"]["no_acceptance_regression_continuing"], "valid")
        self.assertNotIn("continuing_output", winner)
        witness = report["counterexample"]
        self.assertTrue(witness["replayed"])
        self.assertEqual(witness["input"]["fields"][0]["fields"][8], {"list": []})

    def test_dispatch_infers_vesting_schedule_and_replays(self):
        examples = ROOT / "equivalence/examples/linear_vesting"
        scripts = [examples / f"Aiken_1.1.19_SjoerdVisscher_{variant}.cbor_hex"
                   for variant in ("ceiling", "floor")]
        result = subprocess.run(
            [str(CLI), *map(str, scripts), "--bounded", "--steps", "5000",
             "--split-dispatch", "--dispatch-timeout", "30", "--timeout", "30",
             "--wall-timeout", "90", "--json"],
            cwd=ROOT, capture_output=True, text=True, timeout=100)
        report = json.loads(result.stdout)
        self.assertEqual((result.returncode, report["verdict"]), (1, "bounded_regression"), report)
        self.assertNotIn("fixed_datum", report)
        self.assertNotIn("fixed_redeemer", report)
        winner = report["dispatch"]["winning_case"]
        self.assertTrue(winner["continuing_output"])
        self.assertEqual(winner["datum"].count("I ?integer"), 5)
        witness = report["counterexample"]
        self.assertTrue(witness["replayed"])
        self.assertTrue(witness["ledger_validity"]["valid"])
        self.assertTrue(witness["old"]["accepts"])
        self.assertFalse(witness["new"]["accepts"])
        context = witness["input"]["fields"]
        self.assertEqual(context[1], {"constructor": 0, "fields": []})
        schedule = context[2]["fields"][1]["fields"][0]["fields"]
        _, start, end, _, count = [field["int"] for field in schedule[2:]]
        self.assertTrue(start >= end or count <= 0)

    def test_dispatch_discovers_escrow_without_fixed_arguments(self):
        examples = ROOT / "equivalence/examples/two_party_escrow_old"
        # Seed 3 finds the 75 ADA witness in the early redeemer-1 case
        # before successive case timeouts can exhaust the CI deadline.
        result = subprocess.run(
            [str(CLI), str(examples / "Scalus_0.18.2_Unisay.cbor_hex"),
             str(examples / "Plinth_1.67.0.0_Unisay.cbor_hex"), "--split-dispatch", "--seed", "3",
             "--bounded", "--steps", "5000", "--max-inputs", "1", "--max-outputs", "1",
             "--max-signers", "1", "--timeout", "10", "--wall-timeout", "90", "--json"],
            cwd=ROOT, capture_output=True, text=True, timeout=100)
        report = json.loads(result.stdout)
        self.assertEqual(result.returncode, 1, report)
        self.assertEqual(report["verdict"], "bounded_regression", report)
        self.assertNotIn("fixed_datum", report)
        self.assertNotIn("fixed_redeemer", report)
        self.assertIsNotNone(report["dispatch"]["winning_case"])
        witness = report["counterexample"]
        self.assertTrue(witness["replayed"])
        self.assertTrue(witness["ledger_validity"]["valid"])
        tx = witness["input"]["fields"][0]["fields"]
        self.assertEqual(tx[2]["list"][0]["fields"][1]["map"][0]["v"]["map"][0]["v"],
                         {"int": 75000000})

    def test_help(self):
        for args in ([], ["-h"], ["--help"], ["old", "new", "--json", "--help"]):
            with self.subTest(args=args):
                result = subprocess.run([str(CLI), *args], cwd=ROOT,
                                        capture_output=True, text=True, timeout=10)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertTrue(result.stdout.startswith("Usage: "), result.stdout)

    def test_export_paths_require_explicit_dash_prefixed_names(self):
        with tempfile.TemporaryDirectory() as directory:
            script = Path(directory) / "identity.uplc"
            script.write_text("(program 1.1.0 (lam n n))")
            existing = Path(directory) / "--json"
            existing.write_text("existing content")
            args = [str(CLI), str(script), str(script), "--mode", "function"]
            for option in ("--emit-lean", "--emit-assurance"):
                for token in ("--json", "-h", "--help", ""):
                    with self.subTest(option=option, token=token):
                        flags = [option, token] if token == "--json" else [option, token, "--json"]
                        result = subprocess.run(
                            [*args, *flags], cwd=directory, capture_output=True,
                            text=True, timeout=10)
                        self.assertEqual(result.returncode, 3, result.stdout + result.stderr)
                        report = json.loads(result.stdout)
                        self.assertEqual(report["verdict"], "error")
                        self.assertIn(f"{option} expects a path", report["explanation"])
            self.assertEqual(existing.read_text(), "existing content")
            result = subprocess.run(
                [*args, "--emit-lean", "./--json", "--json"],
                cwd=directory, capture_output=True, text=True, timeout=10)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertEqual(json.loads(result.stdout)["verdict"], "equivalent")
            self.assertIn("import Equivalence", existing.read_text())

    def test_assurance_export_rejects_context_conversion(self):
        with tempfile.TemporaryDirectory() as directory:
            evidence = Path(directory) / "evidence"
            result = subprocess.run(
                [str(CLI), "missing.uplc", "missing.json", "--format-new", "blueprint",
                 "--bounded", "--map-context-new", "Migration", "Migration.convert",
                 "--emit-assurance", str(evidence), "--json"],
                cwd=directory, capture_output=True, text=True, timeout=10)
            self.assertEqual(result.returncode, 3, result.stdout + result.stderr)
            report = json.loads(result.stdout)
            self.assertEqual(report["verdict"], "error")
            self.assertEqual(report["explanation"],
                             "--emit-assurance cannot be combined with --map-context-new")
            self.assertFalse(evidence.exists())

    def test_default_validator_rejects_unsupported_uplc_version(self):
        with tempfile.TemporaryDirectory() as directory:
            valid = Path(directory) / "valid.uplc"
            unsupported = Path(directory) / "unsupported.uplc"
            valid.write_text("(program 1.1.0 (lam c (con unit ())))")
            unsupported.write_text("(program 2.0.0 (lam c (con unit ())))")
            for old, new, side in ((unsupported, valid, "OLD"), (valid, unsupported, "NEW")):
                with self.subTest(side=side):
                    result = subprocess.run(
                        [str(CLI), str(old), str(new), "--bounded", "--json"],
                        cwd=ROOT, capture_output=True, text=True, timeout=30)
                    report = json.loads(result.stdout)
                    self.assertEqual((result.returncode, report["verdict"]), (3, "error"), report)
                    self.assertIn(f"{side} uses UPLC 2.0.0, which is unsupported for PlutusV3",
                                  report["explanation"])

    def test_validator_rejects_free_variables_inside_returned_closures(self):
        with tempfile.TemporaryDirectory() as directory:
            closed = Path(directory) / "closed.hex"
            open_term = Path(directory) / "open.hex"
            # UPLC 1.0.0, four lambdas, then a one-based Flat de Bruijn index.
            closed.write_text("01000022220041")
            open_term.write_text("01000022220051")
            flags = ["--format", "flat_hex", "--language", "PlutusV2", "--bounded",
                     "--max-inputs", "1", "--max-outputs", "0", "--max-signers", "0", "--json"]
            for old, new, side in ((open_term, closed, "OLD"), (closed, open_term, "NEW")):
                with self.subTest(side=side):
                    result = subprocess.run(
                        [str(CLI), str(old), str(new), *flags],
                        cwd=ROOT, capture_output=True, text=True, timeout=30)
                    report = json.loads(result.stdout)
                    self.assertEqual((result.returncode, report["verdict"]), (3, "error"), report)
                    self.assertEqual(report["explanation"], f"{side} contains a free variable in its UPLC term.")

            result = subprocess.run(
                [str(CLI), str(closed), str(closed), *flags],
                cwd=ROOT, capture_output=True, text=True, timeout=30)
            self.assertEqual((result.returncode, json.loads(result.stdout)["verdict"]),
                             (0, "bounded_preserved"), result.stdout + result.stderr)

    def test_invalid_arguments_are_tool_errors(self):
        with tempfile.TemporaryDirectory() as directory:
            old_path, new_path = Path(directory) / "old.uplc", Path(directory) / "new.uplc"
            for path in [old_path, new_path]:
                path.write_text("(program 1.1.0 (lam c (con unit ())))")
            for args in [
                    ["old", "new"],
                    ["old", "new", "--inputs", "spending", "--language", "PlutusV2"],
                    ["old", "new", "--inputs", "spending", "--case", "0"],
                    ["old", "new", "--budget", "1", "1", "--left-steps", "1"],
                    ["old", "new", "--budget", "-1", "1"],
                    ["old", "new", "--equivalence"],
                    ["old", "new", "--unknown-option"],
                    *[["old", "new", *args] for args in [
                        ["-j"], ["-j0"], ["-j", "0"], ["-j-1"], ["-jx"], ["-j", "-1"],
                        ["--seed"], ["--seed", "-1"], ["--seed", "nope"],
                        ["--dispatch-cases", "0"], ["--dispatch-timeout", "0"],
                        ["--dispatch-cases", "bad"], ["--dispatch-timeout", "-1"],
                        ["--seed", "4294967296"], ["--seed", "4294967295", "-j2"]]],
                    ["left", "right", "--inputs", "integer", "--case", "0"],
                    *[["left", "right", "--inputs", mode] for mode in [
                        "htlc-refund", "htlc-claim", "vesting-full", "vesting-partial",
                        "escrow-deposit", "escrow-accept", "escrow-refund",
                        "small-context", "medium-context", "integer", "data", "data3", "spending"]],
                    ["left", "right", "--inputs", "data", "--variation", "baseline"],
                    ["left", "right", "--mode", "function", "--inputs", "data3"],
                    ["left", "right", "--raw-context"],
                    ["old", "new", "--datum", "-h"],
                    ["old", "new", "--redeemer", "--help"],
                    ["left", "right", "--bounded", "--max-inputs", "-1"],
                    ["left", "right", "--bounded", "--max-outputs"],
                    ["left", "right", "--bounded", "--max-signers", "not-a-number"],
                    ["left", "right", "--mode", "function", "--inputs", "integer", "--max-inputs", "2"]]:
                with self.subTest(args=args):
                    if args not in [["old", "new"], ["old", "new", "--equivalence"]] and "--budget" not in args:
                        args += ["--budget", "1", "1"]
                    args = [str(old_path) if a in ("old", "left") else
                            str(new_path) if a in ("new", "right") else a for a in args]
                    result = subprocess.run(
                        [str(CLI), "--inputs", "valid-context", *args, "--json"],
                        capture_output=True, text=True, timeout=10)
                    self.assertEqual(result.returncode, 3, result.stdout)
                    self.assertEqual(json.loads(result.stdout)["verdict"], "error")

    def test_malformed_script_is_tool_error(self):
        code, report = self.invoke("not uplc", "(lam n n)")
        self.assertEqual(code, 3, report)

    @unittest.skipUnless(os.name == "posix", "requires POSIX signals")
    def test_interrupt_stops_worker_and_solver(self):
        fixtures = ROOT / "equivalence/examples/uplc-optimize"
        for signum in (signal.SIGINT, signal.SIGTERM):
            with self.subTest(signum=signum), portfolio_z3("block-options", "real") as (env, directory):
                process = subprocess.Popen(
                    [str(CLI), str(fixtures / "choose-list-empty.uplc"),
                     str(fixtures / "choose-list-empty-opt.uplc"), "--mode", "function",
                     "--timeout", "20", "--wall-timeout", "30", "--json"],
                    cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                worker = None
                try:
                    deadline = time.monotonic() + 8
                    while time.monotonic() < deadline and process.poll() is None:
                        if list(directory.glob("*.options")):
                            break
                        time.sleep(0.01)
                    receipts = list(directory.glob("*.json"))
                    if receipts:
                        solver, _ = json.loads(receipts[0].read_text())
                        worker = os.getpgid(solver)
                    self.assertTrue(list(directory.glob("*.options")), "Solver did not reach blocked setup")
                    self.assertIsNotNone(worker)
                    process.send_signal(signum)
                    stdout, stderr = process.communicate(timeout=8)
                    with self.assertRaises(ProcessLookupError):
                        os.kill(worker, 0)
                    self.assert_portfolio_stopped(directory, 1)
                    self.assertEqual(process.returncode, 128 + signum, stdout + stderr)
                finally:
                    if worker is not None:
                        with contextlib.suppress(ProcessLookupError):
                            os.killpg(worker, signal.SIGTERM)
                    if process.poll() is None:
                        process.kill()
                    process.communicate(timeout=10)

    @unittest.skipUnless(hasattr(os, "mkfifo"), "requires POSIX named pipes")
    def test_wall_timeout_stops_blocked_worker(self):
        with tempfile.TemporaryDirectory() as directory:
            blocked = Path(directory) / "blocked.uplc"
            os.mkfifo(blocked)
            with subprocess.Popen(
                [str(CLI), "--inputs", "valid-context", str(blocked), str(blocked), "--format", "textual",
                 "--budget", "1000000", "10000", "--wall-timeout", "5", "--json"],
                env={**os.environ, "LEAN_NUM_THREADS": "1"},
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as process:
                with selectors.DefaultSelector() as selector:
                    selector.register(process.stderr, selectors.EVENT_READ)
                    self.assertTrue(selector.select(timeout=4), "Progress was buffered until worker completion")
                line = process.stderr.readline()
                self.assertIn("Loading scripts", line)
                self.assertIsNone(process.poll(), "Worker finished before live progress was observed")
                stdout, _ = process.communicate(timeout=10)
                self.assertEqual(process.returncode, 2, stdout)
                report = json.loads(stdout)
                self.assertEqual(report["verdict"], "inconclusive")
                self.assertEqual(report["timeout"]["phase"], "loading")
                self.assertIn("during loading scripts", report["explanation"])


if __name__ == "__main__":
    unittest.main()
