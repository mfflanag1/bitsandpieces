#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
paper_python="${COOPGT_PYTHON:-python3}"
case "${1:-}" in
  '') "$paper_python" verification/run_checks.py ;;
  --smt) "$paper_python" verification/run_checks.py --smt ;;
  *) exit 2 ;;
esac
