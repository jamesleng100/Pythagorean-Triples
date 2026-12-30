p='sections/derivative.tex'
s=open(p).read()
s=s.replace('fails has density zero.',r'''fails has density zero. This last conclusion is uniform in $V,u,a,b,c$:
the data may be chosen anew for each $N$.''')
s=s.replace(r'''Let $u:D\to\mathbb R$ be a homomorphism and $F(n)=n^2 u(n)$
for $n>0$. Suppose for some fixed $d\ge2$ and arbitrarily large
$N$ there are $\gg N^{d+1}$ additive cubes in $[N]$ of dimension
$d$ with alternating difference of $F$ equal to zero. Then $u$
is sparse.''',r'''Let $u=u_N:D\to\mathbb R$ be a homomorphism and $F(n)=n^2 u(n)$
for $n>0$. Suppose for some fixed $d\ge2$ and a sequence of
$N\to\infty$ there are $\gg N^{d+1}$ additive cubes in $X_N\subset[N]$
of dimension $d$ with alternating difference of $F$ equal to zero.
On a subsequence, $u_N$ is constant on subsets of $X_N$ of size
$\gg N$. If $u_N=u$ is fixed, then $u$ is sparse.''')
s=s.replace('there are sets $A_N\\subset[N]$,','there are sets $A_N\\subset X_N$,')
s=s.replace('We have obtained $u(n)=c_N$ on sets of density bounded below.', 'We have obtained $u_N(n)=c_N$ on sets of density bounded below.\nSuppose now $u_N=u$ is fixed.')
s=s.replace(r'''space. Let $E_N$ be the subset of the triangle satisfying
\eqref{eq:derivative}. Regard its elements as Gaussian integers''',r'''space. This embedding can be chosen independently at each $N$.
Let $E_N$ be any subsets of the triangles satisfying
\eqref{eq:derivative} with $|E_N|\gg N^2$ on a subsequence.
Allow $u,a,b,c$ to vary with $N$. Regard the elements as Gaussian integers''')
s=s.replace(r'''Use integral coordinates $(x,y)=(L_1(z),L_{1'}(z))$, choosing
$L_1,L_{1'}$ as the coordinates of $\alpha z$ so $x,y>0$.
The image set has size $\gg N^2$ in $[N]^2$. For each $j\ne1$''',r'''Designate any one of the eight forms as $L_1$. Use integral
coordinates $(x,y)=(L_1(z),L_{1'}(z))$, with signs chosen positive
as both original points lie in the triangle. The image set has
size $\gg N^2$ in $[2N]^2$. Discard all $x$ having fewer than
$\delta N$ preimages, with $\delta>0$ sufficiently small that
$\gg N^2$ points remain. Call the surviving projection $X_N$.
For each $j\ne1$''')
s=s.replace('by the bound $N$ on the\nnumber','by the bound $2N$ on the\nnumber')
s=s[:s.index('All vertices in the $x$ direction')]+r'''All vertices in the $x$ direction lie in $X_N$.
Lemma~\ref{lem:cubedensity} with ambient interval $[2N]$ proves
sparsity when $u$ is fixed. In the general case, after passing
to a subsequence, it gives $\gg N$ values of $x$ in $X_N$ with
$u(x)$ constant. By popularity of the projection, we can restrict
the set of $z$ to these values while retaining $\gg N^2$ points.

Repeat this argument on the restricted set for the other seven
forms, one at a time. Thus on $\gg N^2$ points all eight values
$u(L_j(z))$ are fixed at each $N$. Set
\[
 A_\gamma=u(P_1(\gamma z))+a-u(|\gamma|^2),\qquad
 B_\gamma=u(P_2(\gamma z))+b-u(|\gamma|^2)
 \quad(\gamma=\alpha,\beta).
\]
These are constants on this set. Writing $\theta=\arg z$,
\eqref{eq:derivative} says that
\[
 B_\gamma+(A_\gamma-B_\gamma)
 \sin^2(2\theta+2\arg\gamma)=u(|z|^2)+c.
\]
Subtract the two equations. The three functions $1$ and
$\sin^2(2\theta+2\arg\gamma)$ for $\gamma=\alpha,\beta$ are linearly
independent, since $\arg(\alpha/\beta)$ is not a multiple of $\pi/4$.
A nonzero combination vanishes on only boundedly many rays,
each with $O(N)$ points. Hence $A_\gamma=B_\gamma$ for each
rotation, which also gives equality with the right side.
This proves \eqref{eq:derivativeconclusion} on a nonempty part of
$E_N$. Taking $E_N$ to consist only of violations proves the
uniform conclusion by contradiction.
\end{proof}
'''
open(p,'w').write(s)
