from pathlib import Path
s=Path('main.tex').read_text()
a=Path('exploration/root-localtests.tex').read_text()
b=Path('exploration/root-sparsebase.tex').read_text()
b+='\n'+Path('exploration/ordinary-split.tex').read_text()
v=Path('exploration/ordinary-affine.tex').read_text().replace('thm:ordconvergence','thm:ordinaryconv')
w=Path('exploration/review-ordinary-global.tex').read_text()
w=w[w.index(r'\subsection'):]
w=w.replace('Suppose that',r'\begin{proposition}\label{prop:ordglobal}'+'\nSuppose that',1).replace(r'\begin{proof}',r'\end{proposition}'+'\n'+r'\begin{proof}',1)
w=w.replace('come from\n\n'+r'\[','come from\n'+r'\[')
u=Path('exploration/review-ordinary-uniform.tex').read_text()
v+='\n'+w+'\n'+r'\subsection{A continuous limiting distribution}'+'\n\n'+u[u.index(r'\begin{example}'):]
for name,data in [('localtests',a),('sparsebase',b),('ordinary-affine',v)]:
 Path('sections/'+name+'.tex').write_text(data)
s=s.replace(r'\input{sections/ordinaryconv}'+'\n'+r'\fi',r'''\input{sections/ordinaryconv}
\input{sections/localtests}
\input{sections/sparsebase}
\input{sections/ordinary-affine}
\fi''')
Path('exploration/root-moreord.tex').write_text(s)
