"""The GitHub publication gate: fail unless every paper statement is matched."""
from pathlib import Path
import re,sys
root=Path(__file__).resolve().parent.parent
s=(root/'COVERAGE.md').read_text()
rows=re.findall(r'^\| `([^\x60]+)` \| .*? \| (Matched|Partial|Open) \|',s,re.M)
assert len(rows)==54 and len({x for x,_ in rows})==54
pending=[x for x,status in rows if status!="Matched"]
if pending:
    print(f"DO NOT PUBLISH: {len(pending)} of 54 statement matches still open or partial.")
    sys.exit(1)
print("Coverage gate passes. Separately re-run auditing and verify the PDF/TeX before publishing.")
