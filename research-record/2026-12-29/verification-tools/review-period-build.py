from pathlib import Path
for source,target in [('review-erg','review-period'),('shortscalar/scalar','review-period-scalar')]:
 s=Path('/tmp/'+source+'.tex').read_text()
 a=s.index(r'\subsection{Concentration and logarithmic drift}')
 b=s.index(r'\begin{proof}[Proof of Theorem~\ref{thm:derivative}',a)
 c=s.index(r'\begin{proof}',s.index(r'\label{cor:local}',b))
 d=s.index(r'\section{Principal units in both characteristics}',c)
 t=s[:a]+Path('exploration/arithmetic-period.tex').read_text()+'\n'+s[b:c]+Path('exploration/arithmetic-nakayama.tex').read_text()+'\n'+s[d:]
 t=t.replace(r'\input{exploration/scalar-series}',r'\input{exploration/scalar-series}'+'\n'+r'\input{exploration/scalar-order-sharp}')
 Path('/tmp/'+target+'.tex').write_text(t)
