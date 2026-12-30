"""After review-inline.py, simplify its scale-shift step by iterating a small shift."""
from pathlib import Path
import sys
s = sys.stdin.read()
i = s.index('For a fixed $h$ and any fixed finite list $S$')
j = s.index(r'\begin{lemma}\label{lem:finiteatom}', i)
step = Path(__file__).with_name('primary-small-shifts.tex').read_text()
sys.stdout.write(s[:i] + step + '\n' + s[j:])
