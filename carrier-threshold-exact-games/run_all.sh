#!/bin/sh
# Re-run every verifier in this folder; outputs go to outputs/.
# Requires Python 3.10+; leximin.py additionally imports SciPy.
set -e
cd "$(dirname "$0")/verifiers"
python3 -B verify_n7_exact_carrier_counterexample.py         > ../outputs/n7_counterexample.json
python3 -B verify_n7_exact_carrier_counterexample_leximin.py > ../outputs/n7_leximin.json
python3 -B verify_n7_exact_carrier_dummy_extensions.py --max-n 12 > ../outputs/n7_dummy_extensions.json
python3 -B verify_n7_exact_carrier_structure.py              > ../outputs/n7_structure.json
python3 -B verify_n7_exact_carrier_family.py                 > ../outputs/n7_family.json
python3 -B verify_n6_three_level_matrix_classification.py --output ../outputs/n6_three_level_matrix_classification.json > /dev/null
echo "all carrier verifiers passed"
