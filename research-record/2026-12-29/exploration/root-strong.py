from pathlib import Path
src=lambda name: Path('exploration/'+name+'.tex').read_text()
p=Path('sections/actual.tex')
s=p.read_text()
if 'eq:greedymatch' not in s:
 s+='\n'+src('review-ordinary-greedy').split('\n',1)[1].replace('blocks, not depending on the tests or on the averaging\nparameter $N$.','blocks, independent of the tests and the averaging\nparameter $N$.')
 p.write_text(s)
p=Path('sections/ordinary-signed.tex')
s=p.read_text()
if 'There is also a stronger estimate.' not in s:
 s=s.replace(r'\subsection{Recovering finite lists from the rows}',src('review-ordinary-rowplus').split('\n',1)[1].split(r'\begin{proposition}')[0]+'\n'+r'\subsection{Recovering finite lists from the rows}')
 p.write_text(s)
for filename,srcname in [('four','root-four'),('movingatom','root-movingatom'),('ordnorm','root-ordnorm')]:
 text=src(srcname)
 if filename=='ordnorm':
  text+='\n'+src('review-ordinary-triples').split('\n',1)[1].replace(r'The convergence conclusions above hold also for the scalar',r'The scalar convergence and distribution conclusions of'+ '\n'+ r'Theorems~\ref{thm:ordinaryconv} and~\ref{thm:sparsebase}'+ '\n'+ r'hold also for the scalar').replace(r'\ref{thm:sparsebase}: the fixed-fibre calculations',r'\ref{thm:sparsebase} since the fixed-fibre calculations')
 Path('sections/'+filename+'.tex').write_text(text)
s=Path('main.tex').read_text().replace(r'\input{sections/ordinary-affine}'+'\n'+r'\fi',r'''\input{sections/ordinary-affine}
\input{sections/ordinary-signed}
\input{sections/four}
\input{sections/movingatom}
\input{sections/ordnorm}
\fi''')
Path('exploration/root-strong.tex').write_text(s)
