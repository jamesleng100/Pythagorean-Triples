"""Front matter for the working draft. Run after concatenating the eight sections."""
from pathlib import Path
p=Path("local-slopes.tex")
s=p.read_text()
s=s.replace("outside "+r"$\mathscr P$, hence outside"+"\n", "outside\n")
s=s.replace(r"\maketitle",r"""\maketitle
\begin{abstract}
This is an interim simplification of the inverse argument for density
recurrence when $a^2+b^2=c^2$ and the three coefficients are
$a^2,b^2,c^2$. We leave a finite set of local slopes free.
Theorem~\ref{thm:ssstationary} gives a direct projection for the
resulting joining. Section~\ref{sec:sstwo} proves it by comparing
two invariant tensors. Proposition~\ref{prop:ssadmissible}
then gives finite sets of normalized labels on compact sets of
local parameters. We still use the weighted inverse paper and
the arithmetic theorem on finite defects. The passage from these
labels to positive density recurrence remains to be supplied
for this approach. The draft requires independent checking.
\end{abstract}""",1)
s=s.replace(r"Write [K] for \texttt{inverse-colours.tex}",r"Write [K] for \href{https://github.com/jamesleng100/Pythagorean-Triples/blob/18dda915f3e9da136c9a9b2206fb8bb0a3106fc1/inverse-colours.pdf}{the weighted inverse paper}")
p.write_text(s)

