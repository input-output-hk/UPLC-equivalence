.PHONY: build_equivalence clean_equivalence check_equivalence check_equivalence_cli

build_equivalence:
	lake build UplcEquivalence uplc_equiv

clean_equivalence:
	lake clean UplcEquivalence

check_equivalence:
	python3 scripts/check_equivalence_prerequisites.py
	$(MAKE) clean_equivalence
	lake build Tests.Equivalence UplcEquivalence uplc_equiv
	python3 -m unittest discover -s equivalence -p 'test_*.py'
	python3 -m unittest discover -s equivalence/benchmarks

check_equivalence_cli:
	python3 scripts/check_equivalence_prerequisites.py
	$(MAKE) build_equivalence
	python3 -m unittest discover -s equivalence -p 'test_*.py'
