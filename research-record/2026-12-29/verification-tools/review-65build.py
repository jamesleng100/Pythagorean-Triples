from pathlib import Path
import re
s=Path('finite-colours.tex').read_text()
def replace(start,end,data):
 global s
 a=s.index(start)
 b=s.index(end,a)
 s=s[:a]+data+'\n\n'+s[b:]
def src(name): return Path('exploration/'+name+'.tex').read_text().rstrip()
replace(r'\begin{lemma}\label{lem:finiteatom}',r'\section{Lifting the finite-defect equations}',src('primary-profile-short'))
replace('We will need an elementary extension of this statement',r'\subsection{The global conclusion}',src('primary-defect-short'))
s=s.replace('part 1, or\nLemma~\\ref{lem:torsionprincipal}','part 1,')
for repl,output in [('sensors-compact','65'),('sensors-fields','68')]:
 data=src(repl).replace(r'\input{exploration/slopes-fields}',src('slopes-fields'))
 replace(r'\section{Algebraic relations for multiplicative functions',r'\section{Conclusion}',data)
 Path('/tmp/review-'+output+'.tex').write_text(s)
 labels=re.findall(r'\\label\{([^}]*)\}',s); refs=re.findall(r'\\(?:eq)?ref\{([^}]*)\}',s)
 print(len(s.splitlines()),len(labels),len(set(labels)),set(refs)-set(labels))
