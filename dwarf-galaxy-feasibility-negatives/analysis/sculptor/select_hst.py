"""Export only HST design columns from the byte-defined journal table."""
import csv
import hashlib
import re
import sys
from pathlib import Path

base = Path(__file__).resolve().parent
source = Path(sys.argv[1]).read_bytes()
rows = []
for line in source.decode().splitlines():
    if re.match(r'^\s*\d+\.\d+\s+-\d+\.', line):
        rows.append([line[a:b].strip() for a,b in [(0,8),(9,18),(27,33),(42,48),(67,70)]])
assert len(rows) == len({r[-1] for r in rows}) == 119
with (base/'data/hst-design.csv').open('w') as f:
    writer = csv.writer(f)
    writer.writerow(['ra_deg','dec_deg','e_ra_masyr','e_dec_masyr','id'])
    writer.writerows(rows)
print('Source SHA256', hashlib.sha256(source).hexdigest())
