"""Editorial assembly of the short three-colour argument."""
import re

def three(base, finite, header, part):
    def section(name):
        return (base / 'sections' / (name + '.tex')).read_text()

    def replace(s, left, right, value):
        a = s.index(left)
        return s[:a] + value + s[s.index(right, a+len(left)):]

    def take(left, right):
        return part(finite, left, right)

    body = header('Three-colour partition regularity of Pythagorean triples',
                  'Pythagorean triples in three colours', r"""
We give a proof of three-colour partition regularity for the
Pythagorean equation. The pair estimates in the two-colour argument
are just strong enough to force an equality case. In a putative
counterexample, a typical triple would use exactly two colours and
each colour would have conditional probability one third. We use
a simultaneous inverse theorem for triple correlations to compare
the resulting colour functions on compact abelian groups.
Four rational rotations exclude finite groups. In the infinite
case a phase of perfect correlation gives a contradiction.""")
    body += r"""\section{Introduction}
Does every colouring of the positive integers with three colours
contain a monochromatic right triangle with integral sides?
We prove the following recurrence statement. Let
$D=\mathbb Q_{>0}^{\times}$, let $\mathbb E_N$ denote the uniform
average over $1\le n<m\le N$ and write
\[
 P_1=2mn,\qquad P_2=m^2-n^2,\qquad P_3=m^2+n^2.
\]

\begin{theorem}\label{thm:threeproof}
For every $C:\mathbb N\to\{0,1,2\}$ there exist positive integers
$x,y,z$ with
\[
        x^2+y^2=z^2,\qquad C(x)=C(y)=C(z).
\]
More generally, for every probability-preserving action of $D$
on $(X,\mu)$ and every measurable $C:X\to\{0,1,2\}$,
\begin{equation}\label{eq:threemean}
 \liminf_{N\to\infty}\mathbb E_N
 \mu\{x:C(T_{P_1}x)=C(T_{P_2}x)=C(T_{P_3}x)\}>0.
\end{equation}
\end{theorem}

Heule, Kullmann and Marek~\cite{HKM} established the sharp
two-colour threshold $7825$. The arguments of Leng~\cite{Leng}
and Wesley~\cite{Wesley} exploit the fact that a nonmonochromatic
two-colour triple contains exactly one equal pair.
With a third colour, the triple may instead have no equal pair.
For any three entries, if $M$ denotes the monochromatic event
and $R$ the event of three distinct colours, then
\[
       \#\{\text{equal pairs}\}-1=2{\bf1}_M-{\bf1}_R .
\]
For three independent uniform colours the left side has mean zero.
This is the threshold at which the pair bounds of
Frantzikinakis, Klurman and Moreira~\cite{FKM,FKM2} and the common
weights of Leng become useful. After averaging, the left side is
nonnegative. If $M$ disappears, so does $R$. Moreover the three
colour indicators are balanced even after conditioning on an
appropriate factor. For $r>3$ uniform colours the corresponding
mean is $3/r-1<0$, so this step is specific to three colours.

Theorem~\ref{thm:representation} gives a common family of orthogonal
phase lines for several limiting averages. The proof uses
sated extensions as in Austin~\cite{Austin} and the operator
argument in the work on Rokhlin's problem~\cite{OAI}.
For three colours the equality case lets us recover a compact
group from the colours themselves. Lemma~\ref{lem:coset}
describes the possibilities. The two uses of the rotations in
Lemma~\ref{lem:cycle} are quite different. In a finite group, a
bounded number of labels would determine arbitrarily many
pairwise independent labels. In an infinite group, the rotations
classify a phase whose product is constant on the limiting triples.

\section{AI use and methodology}
James Leng asked OpenAI Codex for a proof via an inverse theorem
for multiplicative averages. This version combines the simplified
prime weights and relative mixing argument with the equality case
for three colours. All arguments from this project that are used
below are included here. The
\href{https://github.com/jamesleng100/Pythagorean-Triples}{project repository}
records the drafts and internal checks. This draft awaits independent
mathematical review.

"""
    exact = section('exact')
    body += (part(exact, r'\section{A perfect', r'\begin{theorem}[Perfect')
             + part(exact, r'\begin{theorem}[Asymptotic', r'\begin{proof}[Proof of Theorem~\ref{thm:exact}]')
             .replace('The proof of both theorems uses the same identity', 'The proof uses an identity')
             .replace('Transfer and the finitary bound', 'Transfer to a limiting correlation'))

    mixed = take(r'\section{A reduction', r'\section{Two independent')
    mixed = replace(mixed, 'All phases outside', 'Denote by', r"""All phases outside $\mathscr P$ are aperiodic, meaning that their
averages on each fixed arithmetic progression tend to zero, by
the pretentiousness criterion~\cite[Proposition 4.1]{Fr}.
""")
    mixed = replace(mixed, 'Indeed at least one of', r'\begin{proof}[Proof of Theorem~\ref{thm:mixed}]',
                    part(section('mixed'), 'Indeed at least one of', r'\begin{proof}[Proof of Theorem~\ref{thm:mixed}]'))
    mixed = mixed.replace(r'Let $D=\mathbb Q_{>0}$ act', r"""From now on $[N]$ denotes $\{1,\ldots,N\}$.
Let $D=\mathbb Q_{>0}$ act""", 1)
    body += mixed + take(r'\section{Two independent', 'We record the compact-group consequence.')

    tower = section('tower')
    body += take(r'\section{Relative mixing', r'\subsection{The weighted joining}')
    body += part(tower, r'\subsection{Layouts and limits}', r'\subsection{Two relative estimates}')
    body += r"""Write $J_*$ for any weighted limit of the basic template.

"""
    least = take(r'\subsection{A least factor', r'\begin{lemma}\label{lem:stab}')
    least = least.replace(r'T_{P_i/P_j}f\cdot g', r'T_{Q_i/Q_j}f\cdot g')
    least = least.replace(r'\quad(i\ne j).', r'\quad\text{for each separated pair }i,j.')
    least = least.replace(r'\eqref{eq:scalar} make its averages along all $P_i/P_j$ tend',
                          r'\eqref{eq:sepscalar} make its averages along all separated ratios $Q_i/Q_j$ tend')
    body += least + part(tower, r'\begin{lemma}\label{lem:stab}', 'On the relatively independent square')
    body += take(r'\begin{proposition}\label{prop:independentB}', r'\section{A characteristic factor')

    balance = section('three')
    body += r"""\section{The equality case for three colours}\label{sec:three}
Let $X$ be ergodic. Throughout this section suppose that
a measurable colouring $C$ has zero monochromatic probability
in one weighted joining $J_*(X)$ of the basic triple.
"""
    body += part(balance, 'Identify the three colours', 'depending on')
    body += r"""and by $\mathcal M$
the monochromatic event. We have the pointwise identity
\begin{equation}\label{eq:equal}
 \sum_{1\le i<k\le3}\sum_{j=0}^2 f_j^{(i)}f_j^{(k)}
 =2{\bf1}_{\mathcal M}-{\bf1}_{\mathcal R}.
\end{equation}
Indeed the sum counts equal pairs minus one.

\begin{theorem}\label{thm:three}
In the chosen weighted joining the triple has type $D_2$ almost
surely. Each colour is balanced over $\mathcal H$, that is,
\begin{equation}\label{eq:uniform}
 \mathbb E({\bf1}_{C=j}\mid\mathcal H)=1/3
 \quad(j=0,1,2).
\end{equation}
\end{theorem}
\begin{proof}
Integrate \eqref{eq:equal} in $J_*(X)$ and apply
Theorem~\ref{thm:weighted} with the unused test equal to 1.
The integral of the left side is
\[
 \sum_j\left(2\|(f_j)_{\mathcal I}\|_2^2+\|(f_j)_{\mathcal F}\|_2^2\right).
\]
The right side has integral $-J_*(X)(\mathcal R)$, so every
term vanishes. This proves the first assertion.

"""
    body += part(balance, r'Now multiply \eqref{eq:equal}', 'On any fixed grid and sector use').replace(
        'The averaged right side still tends to zero.', 'The right side still vanishes in this joining.')
    body += r"""\end{proof}

Put $B=\mathsf C(X|\mathcal H)$.
"""
    cor = tower[tower.index(r'\begin{corollary}\label{cor:balanceB}'):]
    body += cor.replace('In an ergodic system of proper three-colourings,',
                        'Under the same hypothesis,').replace('Indeed the rainbow probability is zero there.',
                        r'Indeed both events on the right have probability zero there.')
    body += r"""
One further consequence will be needed in ordinary triangular
limits. For every separated pair in any fixed template the colour
pair tends in law to two independent uniform colours. Indeed
\eqref{eq:uniform} gives $f_j\perp\mathcal H$. The proof of
\eqref{eq:pairabsolute} applies to $Q_i/Q_k$ using \eqref{eq:sepscalar}.
Consequently, on any distinguished triple (three pairwise separated
positions) of zero monochromatic probability in such a limit, the
expected number of equal pairs is one. Its type is $D_2$ almost
surely by \eqref{eq:equal}.

"""
    body += section('crossing')
    body += section('joinings').replace('the tower.', 'the least factor construction.').replace(
                    'By the tower construction', 'By the least factor construction')
    closed = section('closed').replace('The next lemma will', 'The next theorem will')
    closed = closed.replace(r'Consequently $M(X|\{\varnothing,X\})$ holds.',r"""Consequently $M(X|\{\varnothing,X\})$ holds. Indeed every
centered bounded $f$ is orthogonal to $\mathcal H$, so
$f\otimes\bar f$ is orthogonal to the pretentious factor of
the product system as in \eqref{eq:pairabsolute}. The calculation
after \eqref{eq:relativeP} now gives \eqref{eq:M2}.""")
    body += closed + section('cosets')
    body += r"""
\section{Proof of three-colour partition regularity}\label{sec:proof}

\begin{proof}[Proof of Theorem~\ref{thm:threeproof}]
Suppose that \eqref{eq:threemean} fails. Pass to the factor
generated by the countably many translates of the colouring.
Choose $N_l\to\infty$ with summable monochromatic means.
Then on almost every ergodic component the means still tend to
zero along this sequence. Fix such a component $X$.

Use the following averaging procedures.
\begin{enumerate}
\item Take a weighted limit of the basic triple, with the inner
size $\lfloor N_l/(2Q+2)\rfloor$ for each fixed choice of the outer
parameters in Section~\ref{sec:weighted}. The fixed grid and weights
cost a bounded factor, so this triple has zero monochromatic
probability. Section~\ref{sec:three} applies.
\item Take an ordinary triangular limit along $N_l$ for the basic
triple.
\item For each integer $k\ge2$ take an ordinary triangular limit for
the template of Lemma~\ref{lem:labels}, at sizes
$\lfloor c_k N_l\rfloor$ with $c_k>0$ sufficiently small. Each
listed occurrence has zero monochromatic probability in this limit
by the bounded multiplicity comparison in the proof of
Theorem~\ref{thm:closed}.
\end{enumerate}
Every indicated triple in all three cases thus has type $D_2$
almost surely, by Theorem~\ref{thm:three} and the last paragraph
of Section~\ref{sec:three}.

Apply Theorem~\ref{thm:representation} to this countable list
with $B=\mathsf C(X|\mathcal H)$. The type restriction persists
in the extension and in almost every conditional triple.
Write $\omega=\exp(2\pi i/3)$.
"""
    body += part(section('proof'), r'The pullback $f=\omega^C$', r'\end{proof}').replace(
        r'\subsection*{', r'\par\smallskip\noindent\emph{').replace(
        'at one position}', 'at one position.}').replace(
        'every template}', 'every template.}').replace('Infinite groups}', 'Infinite groups.}')
    body += r"""This proves \eqref{eq:threemean}.

"""
    body += take('Finally, an avoiding colouring', r'\begin{thebibliography}').replace(
        'eq:allcolours', 'eq:threemean').replace('an avoiding colouring', 'an avoiding three-colouring',1)
    bib = finite[finite.index(r'\begin{thebibliography}'):]
    for key in ['EP', 'FH', 'FK', 'FM']:
        bib = replace(bib, r'\bibitem{' + key + '}', r'\bibitem{', '')
    body = body.replace(r'If $\nu(D_0)>0$,', r'Write $\nu$ for the law of $U$. If $\nu(D_0)>0$,')
    body = body.replace('This exhausts all cases.\nThis proves', 'The two cases exhaust the possibilities, proving')
    return re.sub(r'\n{3,}', '\n\n', body + bib)
