from pathlib import Path
src=Path('finite-colours.tex').read_text()
def span(a,b,s=src):
    i=s.index(a)
    return s[i:s.index(b,i+len(a))]
raw=Path('exploration/review-logderivative.tex').read_text()
intro=span(r'\section{Rigidity',r'We include the analytic input')
intro+=r'''For varying real homomorphisms there is a useful relative-error
version. Put $D_i=u(P_i)+a_i$, with constants $(a,b,c)$,
and $\Delta=\max_{i,j}|D_i-D_j|$. For every $\epsilon_N\to0$,
\begin{equation}\label{eq:ldapprox}
 \mathbb P_N\{\Delta>0,\
     |P_1^2D_1+P_2^2D_2-P_3^2D_3|\le\epsilon_N P_3^2\Delta\}=o(1).
\end{equation}
We will deduce the simultaneous result for arbitrarily many
levels from this estimate.

'''
atomic=span(r'\subsection{A rare-value estimate',r'In particular for the four leg factors')
atomic+=r'''We also need an approximate version. Let $a_i:D\to\mathbb R$
or all $a_i:D\to\mathbb T=\mathbb R/\mathbb Z$ be homomorphisms,
possibly varying with $N$. Let $\mu_i$ be the law of $a_i(n)$
for uniform $n\in[\lfloor CN\rfloor]$. Uniformly in $s$ and
$R>0$ (with $R<1/4$ on the circle), at any designated slot $i$,
\begin{equation}\label{eq:ldrare}
 \lim_{\eta\downarrow0}\limsup_N
 \mathbb P\left\{
   \left|\sum_j a_j(L_j)-s\right|\le R,\
       \mu_i(B(a_i(L_i),2R))<\eta\right\}=0 .
\end{equation}
Use closed balls in the respective metrics. Majorize the first
indicator by twice $(1-|t|/(2R))_+$ applied to the difference,
periodizing on the circle. This triangular kernel is the Fourier
transform of a probability by the convolution of an interval
with its reflection. Use this integral of characters in place
of the annihilator integral above. In the final second moment
two values must be within $2R$, leaving fewer than $\eta CN$
choices for the second integer at a designated light value of
the first. The same $O(\epsilon)+O_\epsilon(\sqrt\eta)$ results.

\subsection{Multiplicative phases and the continuous coordinates}

Write $z$ for the lattice point and $x=z/N$. Consider completely
multiplicative phases $f_i$ varying with $N$. We need the
following two assertions for products of $f_i(L_i(z))$, also
under any fixed congruence restriction on $z$, meaning a nonempty
union of residue classes. Allow auxiliary forms with constant
tests if needed to have at least three forms.
\begin{enumerate}
\item If one phase has sums $o(N)$ on every fixed residue class
intersected with any interval in $[\lfloor CN\rfloor]$, the
product has mean $o(1)$ against any fixed bounded Riemann-integrable
weight in $x$. This includes a fixed aperiodic phase.
\item If all $f_i$ satisfy
\begin{equation}\label{eq:ldbounded}
           \sum_{p\le CN}|1-f_i(p)|^2/p=O(1),
\end{equation}
then for any such weight $\psi$ of integral zero,
\begin{equation}\label{eq:ldind}
          \mathbb E_z \psi(x)\prod_i f_i(L_i(z))=o(1).
\end{equation}
\end{enumerate}

Here is the common replacement argument. Designate one slot
and suppose that for every fixed modulus $q$, on each of its
residue classes the sums of its phase on all subintervals
agree with the sums of its own residue averages up to $o(N)$.
By residue averages we mean the averages on each such class in
the full interval $[\lfloor CN\rfloor]$. One can then replace
this phase in the product by its residue averages for some fixed
modulus to arbitrarily small error. Indeed approximate the weight
by polygonal steps. Replace the other phases by interval and
residue tests as in Lemma~\ref{lem:atomic}. Fixed residue
restrictions can be imposed by additive character expansion,
absorbing each mode into two forms. Equivalently, approximate
the residue phases on the input box in normalized $L^1$ by
boundedly many Fourier modes on the ambient prime group by
rounding the frequencies and approximating the bounded remaining
frequencies on that box. Earlier periodic replacements can simply
be left among the tests. Now take a common modulus for the cells
and restrictions. Fix one input variable so that the other has
nonzero coefficient on the designated form. On each cell and
residue class that form runs through boundedly many arithmetic
progressions of step the modulus times the absolute coefficient.
Use residue averages at this enlarged modulus and undo the other
approximations. This is allowed since all their bounds were
uniform in the bounded designated test. If the residue averages
are $o(1)$ this proves the first assertion. Replacing all slots
in turn, with each modulus chosen after the earlier ones, leaves
only periodic tests and proves \eqref{eq:ldind} by Riemann sums
once the stated interval condition holds.

'''
atomic+='To verify the condition under '+span(r'Indeed for $f$ satisfying',r'To replace one designated',raw).replace(r'Indeed for $f$ satisfying \eqref{eq:ldbounded} write',r'\eqref{eq:ldbounded}, write')
drift=span(r'\subsection{Concentration',r'\begin{proof}[Proof of Theorem',raw)
drift=drift.replace(r'We claim',r'For every $\epsilon_N\to0$ we claim')
drift=drift.replace(r'Q(x)=0,',r'|Q(x)|\le\epsilon_N\rho,')
drift=drift.replace(r'Each nonzero polynomial vanishes on $O(N)$ lattice points in the'+'\n'+r'polygon, uniformly in the coefficients, a contradiction.',r'''For each such nonzero polynomial, normalize its coefficient
vector and pass to a limit along a subsequence. The resulting
nonzero polynomial has zero set of area zero, a contradiction.''')
drift=drift.replace('at any fixed $t$.','at any fixed $t$.')
drift=drift.replace('positive-density subset. Use','positive-density subset. Use')
drift=drift.replace(r'since $|Q(x)|\le\epsilon_N\rho,$',r'since $|Q(x)|\le\epsilon_N\rho$,')
drift=drift.replace('positive-density event $E$. ','positive-density event $E$.')
rot=span(r'\begin{proof}[Proof of Theorem',r'Subtract to eliminate',raw)
rot=rot.replace(r'the two scalar cases',r'the two scalar cases')
rot=rot.replace(r'''such scalar case, taking $E_N$ to be sets of solutions of
\eqref{eq:derivative} with $|E_N|\gg N^2$ on a subsequence.
Regard their elements as Gaussian integers $m+in$.''',r'''such scalar case. Suppose the event in \eqref{eq:ldapprox}
gives sets $E_N$ of size $\gg N^2$ on a subsequence, taking
$\epsilon_N=0$ in the fixed-defect case. Regard their elements
as Gaussian integers $m+in$.''')
rot+=r'''Subtract to eliminate $u(|z|^2)$. Freezing the additive function
values at each sample gives a homogeneous polynomial
\begin{equation}\label{eq:eightlines}
        Q=\sum_{j=1}^8 c_j L_{j'}^2 L_j^2 u(L_j(z))-P ,
\end{equation}
where $P$ is a fixed homogeneous polynomial of degree four at
each $N$, $c_j$ are fixed nonzero rationals, and $j'$ denotes
the other factor of that leg. Indeed each leg has the form
$d L L'$ with $d=1$ or $2$, and $u(dLL')=u(d)+u(L)+u(L')$
up to the fixed errors. The eight integral linear forms are the
two coordinates and their sum and difference at each rotation,
with positive signs on the intersection polygon. They are
pairwise nonproportional. A coincidence between rotations would
make $\arg(\alpha/\beta)$ a multiple of $\pi/4$, hence its norm
a rational square or twice a rational square, impossible for
the ratio of distinct odd primes.

Write $A_\gamma,B_\gamma,C_\gamma$ for the three values $D_i$
at $\gamma z$ with $u(|\gamma|^2)$ and the fixed defect on the
norm product subtracted from all three, for $\gamma=\alpha,\beta$.
Then $C_\gamma=u(|z|^2)+c$ is common. Write $\Delta_\gamma$
for their diameter. On the unit circle $Q$ is the difference
of the two expressions
\[
             B_\gamma+(A_\gamma-B_\gamma)
                  \sin^2(2\theta+2\arg\gamma).
\]
The constant function and these two squared sines are linearly
independent since $\arg(\alpha/\beta)$ is not a multiple of
$\pi/4$. Thus $|A_\gamma-B_\gamma|\ll\|Q\|$ for both rotations.
At $\theta=\arg z$ each expression differs from the common
$C_\gamma$ by at most $\epsilon_N\Delta_\gamma$.
It follows that
\[
 \Delta_\gamma\le |A_\gamma-B_\gamma|+\epsilon_N\Delta_\gamma,
 \qquad
 |Q(z/N)|\ll\epsilon_N(\Delta_\alpha+\Delta_\beta).
\]
Hence $\|Q\|>0$ and $|Q(z/N)|\ll\epsilon_N\|Q\|$. Clear
denominators of the fixed coefficients in \eqref{eq:eightlines}
and use \eqref{eq:ldclaim} on the polygon specified by the two
rotations lying in the triangle. This contradicts the number
of points and proves the theorem.
\end{proof}

\section{Square relations through arbitrarily many levels}
\label{sec:levels}

'''
lev=span(r'\begin{theorem}[The first differing',r'\begin{proof}')
lev+=r'''\begin{proof}
Embed each countable rational span of the relevant values in
$\mathbb R$. At each $N$ combine the maps and constants into
a single real homomorphism and three constants by taking their
sums with weights $t^j$, $t>0$. At any pair in the event of
\eqref{eq:firstcoord}, the diameter of the three combined
entries has a nonzero leading term of order $t^J$ as $t\to0$.
In the equation of \eqref{eq:ldapprox} every coefficient before
$J$ cancels by equality of the three entries and
$P_1^2+P_2^2=P_3^2$, and the coefficient at $J$ cancels by the
hypothesis on the event. Thus one may take $t=t_N$ so small
that all these pairs belong to the event of \eqref{eq:ldapprox}
with $\epsilon_N=1/N$, since the triangle at this $N$ is finite.
This proves the result.
\end{proof}

'''
mov=r'''\begin{proof}
Put $f_i=\chi_i\circ U_i$. Each phase satisfies
\eqref{eq:ldbounded}, and for every fixed modulus all its
residue averages agree with its mean up to $o(1)$. Indeed
in the proof of \eqref{eq:ldind}, the convolution coefficients
$h(n)$ are supported on integers coprime to that modulus for
large $N$, and $\sum_{n\le CN}|h(n)|=o(N)$. Counting multiples
in any residue class gives the assertion. The successive
replacements there now leave just the product of the means.
This argument applies to arbitrary sequences of characters,
giving the stated uniformity.
\end{proof}

'''
s=src[:src.index(r'\section{Rigidity')]+intro+atomic+drift+rot+lev+src[src.index(r'\begin{corollary}[Lifting from'):]
s=s.replace(span(r'\begin{proof}'+'\n'+r'It suffices to use phases $f=\chi_i\circ U_i$',r'\subsection{Comparing a relation',s),mov)
s=s.replace(span(r'As in Lemma~\ref{lem:moving} the',r'The model',s),r'''Thus the first
assertion preceding \eqref{eq:ldbounded} gives cancellation
of any product with even one such character, also on any fixed
congruence restriction. ''')
s=s.replace(span(r'Its Gowers norms of every fixed order',r'The omitted zeros',s),r'''Its sums on intervals in every fixed residue class are
$O(\sqrt p\log p)$ by the Gauss sum bound and Fourier expansion
of progressions. Divide $[p]^2$ into finitely many polygons
to keep all the forms away from zero and of constant sign.
Using absolute values of forms costs only constant phase factors.
The first assertion preceding \eqref{eq:ldbounded}, with $N=p$,
therefore gives $o(1)$ for that mode. ''')
s=s.replace(span(r'\bibitem{Manners}',r'\bibitem{OAI}',s),'')
s=s.replace(r'''Fixed residue
restrictions can be imposed by additive character expansion,
absorbing each mode into two forms. Equivalently, approximate
the residue phases''',r'''For fixed residue
restrictions use additive characters and approximate
the residue phases''')
s=s.replace(r'coordinates}\n','coordinates}\n')
s=s.replace(r"""$W_N$. On $E$ its norm is comparable to $\rho$, since $Q(x)=0$,
$|H_j(x)|\ge c_0$ and evaluation at $x$ has bounded norm.""",r"""$W_N$. The norm of the projection on $E$ is comparable to
$\rho$. Indeed if
$Q=Q^\perp+tH_j$ then
$|t|c_0\le\epsilon_N\rho+O(\|Q^\perp\|)$ by evaluation at $x$,
giving $\rho\ll\|Q^\perp\|$ for large $N$.""")
s=s.replace(r"""Apply \eqref{eq:derivative} at $\alpha z$ and $\beta z$, dividing
each identity by the square of the corresponding prime norm.""",r"""Consider the left side minus the right side of
\eqref{eq:derivative} at $\alpha z$ and $\beta z$, dividing
each discrepancy by the square of the corresponding prime norm.""")
s=s.replace(r"""Its sums on intervals in every fixed residue class are
$O(\sqrt p\log p)$ by the Gauss sum bound and Fourier expansion
of progressions.""",r"""Extend each such character to a completely multiplicative
phase by assigning value one at $p$. Its sums on intervals up
to $Cp$ in every fixed residue class are $O_C(\sqrt p\log p)$
by the Gauss sum bound and Fourier expansion of progressions,
with at most $O_C(1)$ changed terms at multiples of $p$.""")
s=s.replace(r"""nonconstant product has an aperiodic factor. Take a limiting
law again. For any value of this torus coordinate there are""",r"""nonconstant product has an aperiodic factor. Take a limiting
law again, including $Q$ in the compactified coefficient space
so the closed conditions on the annulus pass to the limit.
For any value of this torus coordinate there are""")
s=s.replace(r"""Write $z$ for the lattice point and $x=z/N$. Consider completely""",r"""\begin{lemma}\label{lem:ldreplace}
Write $z$ for the lattice point and $x=z/N$. Consider completely""").replace(r"""\end{enumerate}

Here is the common replacement argument.""",r"""\end{enumerate}
\end{lemma}
\begin{proof}
Here is the common replacement argument.""")
s=s.replace('per divisor.\n\n\\subsection{Concentration and logarithmic drift}', 'per divisor.\n\\end{proof}\n\n\\subsection{Concentration and logarithmic drift}')
s=s.replace(r'assertion preceding \eqref{eq:ldbounded}',r'assertion of Lemma~\ref{lem:ldreplace}')
s=s.replace(r"""The first assertion of Lemma~\ref{lem:ldreplace}, with $N=p$,""",r"""The first assertion of Lemma~\ref{lem:ldreplace}, with $N=p$,""")
s=s.replace(r"""Each such nonzero""",r"""Each such nonzero""")
s=s.replace(r"""$x=z/N$. Consider completely
multiplicative phases $f_i$ varying with $N$. We need the
following two assertions for products of $f_i(L_i(z))$, also""",r"""$x=z/N$. For completely
multiplicative phases $f_i$ varying with $N$, the following hold
for products of $f_i(L_i(z))$, also""")
s=s.replace(r"""Allow auxiliary forms with constant
tests if needed to have at least three forms.""",r"""One may append auxiliary forms with constant
tests if needed to have at least three forms.""")
s=s.replace(r"""For every $\epsilon_N\to0$ we claim""",r"""Here $x=z/N$ and $z$ is sampled as in Lemma~\ref{lem:atomic}.
For every $\epsilon_N\to0$ we claim""")
s=s.replace(r"""agree with the sums of its own residue averages up to $o(N)$.""",r"""agree with the sums of its own residue averages up to $o(N)$.""")
s=s.replace(r'of $p$. Divide $[p]^2$ into finitely many polygons', 'of $p$.\\nDivide $[p]^2$ into finitely many polygons'.replace('\\n','\n'))
Path('/tmp/review-logcombine.tex').write_text(s)
Path('exploration/review-logcombined.tex').write_text(span(r'\section{Rigidity',r'\begin{corollary}[Lifting from',s))
