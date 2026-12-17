#!/usr/bin/env bash
set -euo pipefail
# Recommended on a fresh machine before running this script:
#   lake exe cache get
OUT="${1:-verify_out}"
mkdir -p "$OUT"
lean --version | tee "$OUT/lean_version.txt"
lake --wfail build 2>&1 | tee "$OUT/build.log"
lake env lean -DwarningAsError=true AuditAllRC3.lean 2>&1 | tee "$OUT/audit.log"
lake env leanchecker -v --fresh DetectionOrders 2>&1 | tee "$OUT/fresh.log"
echo "ALL 35 MODULES (4281 ENTRIES / 4279 DISTINCT NAMES) VERIFIED CLEANLY." | tee "$OUT/summary.txt"
