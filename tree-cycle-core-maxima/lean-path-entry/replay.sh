#!/usr/bin/env bash
set -euo pipefail
lake build
lake env lean AuditPath.lean
while IFS= read -r path; do
  mod="${path%.lean}"
  mod="${mod//\//.}"
  echo "Checking $mod"
  LEAN_NUM_THREADS=1 lake env leanchecker --verbose "$mod"
done < NEW_MODULES.txt
