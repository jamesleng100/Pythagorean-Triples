s=open('main.tex').read().replace(r'\input{sections/inverse}',r'''\input{sections/torsion}
\input{sections/primary}
\input{sections/inverse}''')
open('main.tex','w').write(s)
s=open('sections/references.tex').read().replace(r'\bibitem{Wesley}',r'''\bibitem{TV} T.~Tao and V.~Vu, \emph{Additive Combinatorics},
Cambridge Studies in Advanced Mathematics \textbf{105},
Cambridge University Press, 2006.

\bibitem{Wesley}''')
open('sections/references.tex','w').write(s)
p='sections/exact.tex'
s=open(p).read().replace(r''' [n]F=F+(n^2-1)B_0,\qquad [n]G=G+(n^2-1)B_0,\qquad
 [n]H=F+G+(n^2-2)B_0,\qquad B_0=F+G-H''',r''' \begin{gathered}
 [n]F=F+(n^2-1)B_0,\qquad [n]G=G+(n^2-1)B_0,\\
 [n]H=F+G+(n^2-2)B_0,\qquad B_0=F+G-H .
 \end{gathered}''')
open(p,'w').write(s)
for name in 'tower joinings proof'.split():
 p='sections/'+name+'.tex'
 s=open(p).read()
 for obj in ['Y|U','Y|\\mathcal H','X|\\mathcal H','X|\\mathcal I']:
  s=s.replace('C('+obj, r'\mathsf C('+obj)
 s=s.replace(r'C\big(J_',r'\mathsf C\big(J_')
 open(p,'w').write(s)
