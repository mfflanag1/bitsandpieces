"""Select the original survey members using only the published flag and LOS columns."""
import csv
import sys
from pathlib import Path
base = Path(__file__).resolve().parent
with open(sys.argv[1]) as f, (base/'data/los.csv').open('w') as out:
    lines = (s for s in f if not s.startswith('#') and s.strip())
    writer = csv.writer(out)
    writer.writerow(['ra_deg','dec_deg','v','err'])
    for row in csv.DictReader(lines, delimiter='\t'):
        if row['Mem'].strip() == 'm' and float(row['e_Vlos']) > 0:
            writer.writerow([row[k].strip() for k in ('RAJ2000','DEJ2000','Vlos','e_Vlos')])
