from pathlib import Path
import re
s=Path('/tmp/review-65.tex').read_text()
def repl(start,end,name):
 global s
 a=s.index(start);b=s.index(end,a)
 s=s[:a]+Path('exploration/ergodic-'+name+'.tex').read_text().strip()+'\n\n'+s[b:]
repl(r'Let $\mathscr A=\{n\mapsto',r'\section{Relative mixing and a tower of factors}',"weights")
repl(r'\subsection{Two relative estimates}',r'\section{The operator argument at a crossing}',"least")
repl(r'\subsection{Sating the extensions}',r'\subsection{From crossings to one list of lines}',"sating")
repl(r'Write $t=|I|$ and choose',r'\section{A restriction on projective actions}',"box")
repl('both laws at that cell.\n\\end{proposition}',r'\section{An inverse theorem for limits of triple correlations}',"cross-reference")
s=s.replace('both laws at that cell.','both laws at that cell.')
s=s.replace('the lines exact for\nMoreover','the lines exact for\nboth laws at that cell.\nMoreover')
Path('/tmp/review-erg.tex').write_text(s)
labels=re.findall(r'\\label\{([^}]*)\}',s);refs=re.findall(r'\\(?:eq)?ref\{([^}]*)\}',s)
print(len(s.splitlines()),len(labels),len(set(labels)),set(refs)-set(labels))
print(s[s.index('At every cell the row-active'):s.index('At every cell the row-active')+480])
