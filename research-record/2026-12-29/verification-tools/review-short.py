from pathlib import Path
import re
from collections import Counter
import difflib
data=Path('/tmp/review-short.tex').read_text().splitlines()
src={p.stem:p.read_text().splitlines() for p in Path('sections').glob('*.tex')}
P={(k,i):v for k,g in src.items() for i,v in enumerate(g)}
U=set(P.values())
ranges=sorted(set([i for i,x in enumerate(data) if x.startswith('\\section{')]+[0, len(data)]))
for a,b in zip(ranges,ranges[1:]):
 c=Counter(k for k,g in src.items() for s in data[a:b] if len(s)>10 and s in g)
 print(f'{a+1}--{b} ({sum(x not in U for x in data[a:b])} new lines)',c.most_common(6))
with open('/tmp/review-new.txt','w') as out:
 for i,s in enumerate(data):
  if s not in U: print(f'{i+1:5d}\t{s}',file=out)
with open('/tmp/review-lines.txt','w') as out:
 for i,s in enumerate(data):
  print(f'{i+1:5d}\t'+(' ' if s in U else '*')+' '+s,file=out)
