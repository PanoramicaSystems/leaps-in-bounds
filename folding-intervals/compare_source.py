"""Compare the baseline to every relevant theorem literal at PR 622."""
import csv, re, sys, hashlib
from pathlib import Path

data=Path(sys.argv[1]).read_bytes()
if hashlib.sha256(data).hexdigest()!='84ca13e9d4303b36b1f8a1826038c4f47063cc69abe2d0692b918a33e7774916':
    raise SystemExit('Expected the unmodified PR 622 module at e7798d4')
values=re.findall(r'theorem upper_\d+_\d+\s*:\s*UpperBound\s+(\d+)\s+(\d+)\s+(\d+)\s*:=',data.decode('utf8'))
pairs={(m,n):v for m,n,v in values}
if len(values)!=38 or len(pairs)!=38:
    raise ValueError('Missing theorems')
with Path(__file__).with_name('pr622.tsv').open() as f:
    table=list(csv.reader(f,delimiter='\t'))[1:]
    if len(table)!=38 or pairs!={(m,n):v for m,n,v in table}:
        raise ValueError('Table discrepancy')
print('PASS. All 38 baseline entries match the pinned Lean source.')
