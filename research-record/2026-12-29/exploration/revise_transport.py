from pathlib import Path
p=Path('sections/transport.tex')
s=p.read_text()
s=s[:s.index('We start with two facts')] + r'''In this section $r=P_1/P_2$ when used as a single ratio in the
ordinary triangle average. As before $r_i=P_i/P_3$.
Write $V=M\otimes\mathbb Q$, with the action of $H$ extended to it,
and put $R(h)=(\theta\sigma h)^{-2}h$. As $K$ is normal and
has finite orbits in $V$, $\Lambda$ acts on the set of those
finite orbits.

If $v\ne0$,
''' + s[s.index('then for $s=r_1'):]
s=s.replace(r'''Put
\[
 \Sigma=''',r'''For $s=r$ we also have the uniform estimate
\begin{equation}\label{eq:uniformorbits}
 \sup_w\mathbb E_N {\bf1}_{\gamma(r)Kv=Kw}\longrightarrow0
 \qquad(v\ne0).
\end{equation}
Clear denominators in $v$. On the event for any one target,
$h(r,u)v$ belongs to a list of at most $|E|\,|Kv|$ possibilities,
uniformly in $u$ and in the target. This uses normality of $K$
and \eqref{eq:quasilift}. If the event has probability $\delta$,
two independent samples $r,r'$ therefore give the same transported
label with probability at least $\delta^2/(|E|\,|Kv|)$ at each
$u$. The integral of this collision probability over $u$ is
the left side of \eqref{eq:M2} for $F_v,\overline{F_v}$, by
fibrewise orthogonality. This proves \eqref{eq:uniformorbits}.

Put
\[
 \Sigma=''')
s=s.replace(r'''Again this is an $H$-submodule unchanged by allowing finitely
many errors.''',r'''This is an $H$-submodule unchanged by allowing finitely
many errors, by commutativity modulo $K$ and finiteness of
the $K$-orbits.''')
s=s.replace(r'''The conclusions on sparse vectors, \eqref{eq:noquasiatom}
and Lemma~\ref{lem:quasiactual} persist.''',r'''Estimates \eqref{eq:noquasiatom}, \eqref{eq:uniformorbits}
and Lemma~\ref{lem:quasiactual} persist.''')
s=s.replace(r'''Thus the definitions
of sparsity and $\Sigma$ and estimate \eqref{eq:noquasiatom}
are unchanged.''',r'''Thus $\Sigma$ is unchanged and both estimates persist.
In \eqref{eq:uniformorbits} a single target orbit for the new
map allows only a bounded number of target orbits for the old
one, by applying the inverse corrections.''')
s=s.replace(r'''In the coordinates of Lemma~\ref{lem:reduceframe}, there is no
nonzero sparse vector in $V/\Sigma$. Thus for each $v\notin\Sigma$,''',r'''In the coordinates of Lemma~\ref{lem:reduceframe},
for each $v\notin\Sigma$,''')
s=s[:s.index(r'Suppose $\bar v\ne0$ is sparse.')] + r'''Put $z=\bar v$. If $r\mapsto\gamma(r)Kz$ is injective,
the estimate follows since a fixed ratio determines the slope
and has probability $O(1/N)$ uniformly. Otherwise compare two
distinct ratios with the same image. Choose lifts of their
images under $\gamma$, adjusting one lift on the left by $K$
so the two lifts take $z$ to the same vector. Their quotient
gives $g\in H$ such that $gz=z$ and $t=\theta\sigma g\ne1$.

''' + s[s.index('The operator $g-1$ is invertible'):]
s=s.replace(r'''with $gv'=v'$. For every indicated lift $a$, the vector
$av'\in w+\Sigma$ is fixed by $aga^{-1}=gk$ for some $k\in K$.''',r'''with $gv'=v'$. For every $a\in\operatorname{Stab}_H(z)$,
$av'\in v'+\Sigma$ is fixed by $aga^{-1}=gk$ for some $k\in K$.''')
s=s.replace(r"(gk-1)(av'-w)=-(gk-1)w",r"(gk-1)(av'-v')=-(gk-1)v'")
s=s.replace(r'''$Kw$ is finite. Span''',r'''$Kv'$ is finite. Span''')
s=s.replace(r'''of $gk-1$ on $\Sigma$ preserve $N_0$ and have
only finitely many restrictions there, by the same calculation
with time $t$ and the finite image on $N_0$. Thus $av'$ takes
only finitely many values. This contradicts \eqref{eq:noquasiatom}
for $v'\ne0$ and $s=r_1/r_2$. The asserted uniform estimate
follows from Lemma~\ref{lem:deftight} applied modulo the
stabilizer of $K\bar v$.''',r'''of $gk-1$ on $\Sigma$ preserve $N_0$ and have
only finitely many restrictions there, by the same calculation
with time $t$ and the finite image on $N_0$. Thus
$\operatorname{Stab}_H(z)v'$ is finite. The set of values of
$av'$ above any specified value of $az$ has the same finite
size, by translating this orbit. A specified $K$-orbit of
$az$ has size $|Kz|$. Consequently a single target downstairs
allows only a uniformly bounded number of targets upstairs.
Apply \eqref{eq:uniformorbits} to $v'\ne0$.''')
p.write_text(s)
