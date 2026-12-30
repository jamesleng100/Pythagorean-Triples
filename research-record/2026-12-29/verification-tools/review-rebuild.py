from pathlib import Path
p=Path('/tmp/review-atoms.tex').read_text(); a=p.index(r'\section{Algebraic relations for'); b=p.index(r'\section{Conclusion}',a)
p=p[:a]+Path('exploration/sensors-frobenius.tex').read_text()+'\n'+p[b:]
Path('/tmp/review-froball.tex').write_text(p)
s=Path('squares.tex').read_text().replace(r'\input{squares/elementary}',Path('squares/elementary.tex').read_text())
a=s.index(r'\input{squares/fifths}'); f=Path('squares/fifths.tex').read_text();f=f[:f.index('For each base consider the bits')]+Path('exploration/review-fifths-sharper.tex').read_text()+r'\end{proof}'+'\n'
s=s.replace(r'\input{squares/fifths}', f)
Path('/tmp/review-sharp5.tex').write_text(s)
