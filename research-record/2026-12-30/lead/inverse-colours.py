"""Assemble the single-file alternative proof from the local finite-colour draft.

Run from repository root with Python 3. Place this script and ic-*.tex
in one directory. The generated TeX can subsequently be used on its own.
"""
from pathlib import Path

d = Path(__file__).resolve().parent
def piece(name):
    return (d / ('ic-' + name + '.tex')).read_text().strip() + '\n'

s = Path('finite-colours.tex').read_text()
def edit(a, b):
    global s
    assert s.count(a) == 1, a
    s = s.replace(a, b)

def cut(a, b, text=''):
    global s
    i = s.index(a)
    j = s.index(b, i + len(a))
    s = s[:i] + text + s[j:]

edit(r'\documentclass[11pt]', r'\documentclass[10pt]')
edit(r'\newcommand{\drafttitle}{Partition regularity of Pythagorean triples}',
     r'\newcommand{\drafttitle}{A weighted inverse theorem for Pythagorean triples}')
cut('We propose a proof that', r'\end{abstract}', piece('intro'))
cut('We adapt the method of sated', "multidimensional Szemer", piece('plan'))
edit('ref{sec:obstruction}. A single set', 'ref{sec:reference}. A single set')
cut(r'\clearpage'+'\n'+r'\tableofcontents', r'\section{A reduction', '\\tableofcontents\n\n')
cut(r'\section{The operator argument', r'\label{sec:crossing}',
    piece('recurrence') + '\n' + r'\section{The operator argument at a crossing}')
cut(r'\section{A finite obstruction to recurrence}',r'\section{A restriction on projective actions}')
cut(r'\begin{theorem}\label{thm:quasirec}','We treat two cases together.')
cut('For $s=r$ we also have the uniform estimate',r'In positive characteristic let $\Sigma=0$.')
cut(r'\subsection{Reducing the normalized action}',r'\section{The geometry of the sets of labels}')
cut(r'\begin{corollary}\label{cor:connectedgroups}',r'\subsection{A space of finite sets')
cut(r'\begin{theorem}\label{thm:torsionreduction}',r'\section{Algebraic relations',piece('torsion')+'\n')
cut(r'\section{Conclusion}',r'If \eqref{eq:allcolours} failed',piece('inverse')+r"""
\section{The finite-colour conclusion}\label{sec:conclusion}
\begin{proof}[Proof of Theorem~\ref{thm:allcolours}]
For every ergodic system Theorem~\ref{thm:squarefactor} and
Proposition~\ref{prop:reference} give strictly positive monochromatic
probability in the weighted joining.

""")
def worker(n):
    return next((d.parent / 'verification-dec30').glob(str(n)+'-*.tex')).read_text()
t = worker(324)
t = t[:t.index('Here is a direct way')] + piece('profile') + '\n' + t[t.index('Call a system'):]
t += '\n' + worker(325) + '\n' + worker(326) + '\n\\end{proof}\n\n' + worker(327)
t = t.replace(r'\subsection{The shape of two finite sets}',r'\par\smallskip\noindent\emph{The shape of two finite sets.}')
t = t.replace(r'\subsection{The resulting formula}',r'\par\smallskip\noindent\emph{The resulting formula.}')
edit(r'\addcontentsline{toc}{section}{References}',piece('density')+'\n'+t+'\n'+worker(330)+'\n'+piece('scaled')+'\n'+r'\addcontentsline{toc}{section}{References}')
edit(r'\bibitem{EP}',r"""\bibitem{Earlier} OpenAI Codex,
\href{https://github.com/jamesleng100/Pythagorean-Triples/blob/01969fe437a8b61303c80d0747ca5992c2872f59/finite-colours.pdf}{Partition regularity of Pythagorean triples},
earlier research draft, December 2026. See also the version
communicated by J.~Leng, \href{https://hexagonmath.org/2612.11841v2}{Hexagon 2612.11841v2}.

\bibitem{EP}""")
Path('inverse-colours.tex').write_text(s)
