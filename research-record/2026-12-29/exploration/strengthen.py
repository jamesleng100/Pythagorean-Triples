from pathlib import Path
p=Path("sections/cosets.tex")
s=p.read_text()
s=s[:s.index(r'\item If all three are infinite')]+r'''\item If all three orders are infinite, each $K_i$ is isomorphic
to the circle. Each $f_i$ has a unique largest Fourier coefficient
in absolute value, of magnitude $3\sqrt3/(2\pi)$. Let $U_i$ be the
orthogonal projection of $f_i$ onto that character line divided by
its $L^2$ norm. Then
\[
 U_1(x_1)U_2(x_2)U_3(x_3)=-1
 \qquad \nu\text{-almost surely}.
\]
'''+s[s.index(r'\end{enumerate}'):]
s=s[:s.index('For a discontinuous')]+r'''For a finite-valued function with no continuous representative
there is a point in the essential closures of two of its colour
classes. Here essential closure means that every neighbourhood
meets the class in positive measure. Otherwise these finitely
many closed sets form a clopen partition and give a continuous
representative. Take such points $x_0,y_0$ for $f_1,f_2$ respectively
and put $z_0=t-x_0-y_0$. Continuity forces $g_1(x_0)$ and $g_2(y_0)$
to be vertices of the triangle, say $v$ and $w$. The convolutions
defining the $g_i$ are continuous at every point by continuity of
translations in $L^2$. An average of phases with modulus one is
constant almost surely. Hence for almost every $r$
\[
 f_2(y_0+r) f_3(z_0-r)=v,\qquad
 f_1(x_0+r) f_3(z_0-r)=w .
\]
Consequently
\[
 A(r):=v f_1(x_0+r)=w f_2(y_0+r),\qquad
 f_3(z_0-r)=vw\,\overline{A(r)}.
\]
The restriction \eqref{eq:cosetD} now reads
$A(r)A(s)\overline{A(r+s)}\ne1$ for almost every $r,s$.

Write $e(t)=\exp(2\pi it)$ and $A(r)=e(a(r)/3)$ with integer
representatives. The difference $a(r)+a(s)-a(r+s)$ modulo three
has a unique lift $D(r,s)\in\{1,2\}$ almost everywhere.
Observe that
\[
 D(r,s)+D(r+s,h)=D(r,s+h)+D(s,h)
\]
as an \emph{integer} identity almost everywhere. The two sides
agree modulo three and both belong to $\{2,3,4\}$. All four
pairs in the identity have Haar law on $J^2$. Integrating in
$h$ gives
\[
 D(r,s)=\phi(r)+\phi(s)-\phi(r+s),\qquad
 \phi(r)=\int D(r,h)\,dh\in[1,2].
\]
Thus $\chi=e((a-\phi)/3)$ satisfies the character equation almost
everywhere and agrees almost everywhere with a continuous character.
Indeed take any nonzero Fourier coefficient of $\chi$, say at
$\gamma$, and integrate the equation
$\chi(r+s)=\chi(r)\chi(s)$ against $\overline{\gamma(s)}$.
It gives $\chi(r)=\gamma(r)$ almost everywhere.

If $\chi$ had finite image, its kernel would be open. For almost
every $r$ there in the kernel, $\phi(r)$ is an integer, so it is
one of the endpoints 1 and 2. Its defining average then forces
$D(r,s)=\phi(r)$ for almost every $s$. This implies
$A(r+s)=\chi(r)A(s)=A(s)$. Averaging over the kernel gives a
continuous representative for $A$ factoring through the finite
quotient, a contradiction. Therefore $\chi$ is onto the circle.

Write $\chi(r)=e(\theta(r))$ with $\theta(r)\in[0,1)$.
Since $a-\phi=3\theta\bmod 3$ and $\phi\in[1,2]$, we have
\[
 A(r)=q(\theta(r)),\qquad q(u)=\omega^{2+\lfloor3u\rfloor}
      \quad(0\le u<1)
\]
away from the three endpoints, a null set. In particular $\chi$
generates $\widehat J$ by the support hypothesis, and $J$ is
isomorphic to the circle. The first Fourier coefficient is
\[
 \widehat q(1)=3\omega^2\int_0^{1/3}e(-u)\,du
             =-\frac{3\sqrt3}{2\pi}.
\]
Its magnitude exceeds $1/\sqrt2$, so by Parseval it is the unique
largest in magnitude. At the point $(x_0+r,y_0+s,z_0-r-s)$ the
three normalized projections are
\[
 -\bar v\chi(r),\qquad -\bar w\chi(s),\qquad
 -vw\,\overline{\chi(r+s)}.
\]
Their product is $-1$, proving part 3.
\end{proof}

The finite case needs its own argument. On $J=\mathbb F_3^2$
put $a(x,y)=x+y-(x-y)^2$ and use $f_1=f_2=\omega^a$,
$f_3=\omega^{a+1}$ on the coset $z_1+z_2+z_3=0$. The functions
are balanced since $x+y$ and $x-y$ are independent. Writing
$u,v$ for the first two values of $x-y$, the sum of exponents
is $1-u^2-v^2-(u+v)^2=1+(u-v)^2\ne0$ in $\mathbb F_3$.
Each function has three coefficients of equal magnitude $1/\sqrt3$
at the characters $\omega^{x+y+j(x-y)}$, $j\in\mathbb F_3$,
by direct summation. These characters generate the dual.
'''
s=s.replace('For almost\nevery $r$ there in the kernel','For almost\nevery $r$ in the kernel')
p.write_text(s)
p=Path("sections/proof.tex")
s=p.read_text()
s=s[:s.index('It remains that $n=')]+r'''It remains that $n=\infty$ almost everywhere.
For almost every $u$ the projection of $f$ onto the line with
largest absolute coefficient in $\mathcal L(u)$ is unique, by
part 3 of Lemma~\ref{lem:coset} for the ordinary basic joining.
Define $W_0$ to be the negative of this projection divided by
its fibre $L^2$ norm. This is a measurable phase by the common
enumeration of the lines. Its conditional mean over $U$ is zero
by balance. No choice of isomorphisms with the circle is needed
in defining it. By the product identity in the lemma the three
values of $W_0$ have product one in the ordinary joining. Hence
'''+s[s.index(r'\['+'\n'+r' \liminf_N\mathbb E_N\int'):]
p.write_text(s)

