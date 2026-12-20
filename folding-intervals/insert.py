"""Insert structural checks into a temporary copy of the PR module."""
import hashlib
from pathlib import Path
import sys

src=Path(sys.argv[1]).read_bytes()
if hashlib.sha256(src).hexdigest()!='84ca13e9d4303b36b1f8a1826038c4f47063cc69abe2d0692b918a33e7774916':
    raise SystemExit('Expected the unmodified PR 622 module at e7798d4')
suffix='end LeapsInBounds.Proofs.MapFoldingCatalan'
insert=Path(__file__).with_name('extra.lean.txt').read_text(encoding='utf-8')
print(src.decode('utf-8').replace(suffix,insert+'\n'+suffix),end='')
