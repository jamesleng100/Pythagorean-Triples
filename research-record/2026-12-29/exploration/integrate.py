s=open('main.tex').read().replace(r'\input{sections/inverse}',r'''\input{sections/field}
\input{sections/derivative}
\input{sections/levels}
\input{sections/scalar}
\input{sections/sparse}
\input{sections/connected}
\input{sections/inverse}''')
open('main.tex','w').write(s)
s=open('sections/references.tex').read().replace(r'\bibitem{Davis}',r'''\bibitem{BGS} A.~Balog, A.~Granville and K.~Soundararajan,
\href{https://dms.umontreal.ca/~andrew/PDF/MultAPs.pdf}{Multiplicative functions in arithmetic progressions},
Ann. Sci. Math. Qu\'ebec \textbf{36} (2012), 1--25.

\bibitem{Davis}''').replace(r'\bibitem{FKM}',r'''\bibitem{FH} N.~Frantzikinakis and B.~Host,
\href{https://arxiv.org/abs/1403.0945}{Higher order Fourier analysis of multiplicative functions and applications},
arXiv:1403.0945v2.

\bibitem{FKM}''').replace(r'\bibitem{OAI}',r'''\bibitem{Manners} F.~Manners,
\href{https://arxiv.org/abs/1811.00718}{Quantitative bounds in the inverse theorem for the Gowers $U^{s+1}$-norms over cyclic groups},
arXiv:1811.00718v2.

\bibitem{OAI}''')
open('sections/references.tex','w').write(s)
p='sections/field.tex'
s=open(p).read().replace('extension theorem. The fundamental','extension theorem~\\cite{EP}. The fundamental')
open(p,'w').write(s)
