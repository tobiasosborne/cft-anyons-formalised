# Review 1 of ramond-local-equivalence

Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). Date: 2026-12-23.

Verdict: ACCEPT

Read at 8d40e4be. The interface was changed during the review (cd66e6bb: the undeclared inputs oscillatory-fourier, arc-lifts and turn-arc were added and ramond-one-particle.sign was removed). I read
that change too. The proof files are the same, and `db.py check` is now ok.

## Findings

1. **nit**, preamble. `mathlib-addcircle-haar-volume` is a declared input but is not cited. Cite it where $\int_{\RR/\ZZ}$ is identified with the integral over $(0,1)$, as split-rotation does. Lean needs it there, because `fourierCoeff` is taken for the Haar measure.
2. **nit**, names. "From here on" after ⟨1⟩5 the letter $c$ is the right end of the interval of $I$, and from "The unitary" on it is the field. $K$ is the even space of $F_2$ and $K_n$ are arcs. Nothing after ⟨1⟩24 uses the endpoints, so no step is affected.
3. **nit**, `notes` in module.toml. They describe an older plan: $Q$ with the values in the other order, $E_N$ and $E_R$ for $T$ and $T'$, and a rotation for a second arc for the images of the pairs. The proof uses one rotation, for the arc $J$, and its first value is the antiperiodic one.

## Checked

- **The statement.** It is what §3 of the brief needs, and it is true by the argument below. `ProperArc` asks for a complement with interior, so the closure of $I$ is never the whole circle, and `exists_turn_arc` gives $b<c<b+1$ strictly. The point of $a$ may be an endpoint of $I$. In the Lean form of `unitary` the order $c_2(y)c_2(y')$ against $c(x)c(x')$ and the direction $W\colon K\to H$ agree with the text. The brief's own sketch asks for $s=0$ near $a$, which is impossible if $\TurnPt a$ is an endpoint of $I$ and $s=1$ on the lift. The proof does not ask for it.
- **Arcs, ⟨1⟩5–⟨1⟩8.** Both cases satisfy all inequalities: $c<a+1$ gives $q<a+1\le b+1=p+1$, and $c=a+1$ gives $a=c-1<b$ and $q=a+1<p+1$. $J$ and all $K_n$ have their lifts in $(a,a+1)$, where the turn point is injective, so disjoint intervals give disjoint arcs. $0<q-p<1$ gives $r>0$ and $\beta\ge1$ on $[p,q]$.
- **The rotation, ⟨1⟩9–⟨1⟩13.** The four products respect the two kinds of functions. The mixed terms cancel. The inverse $k=\kappa h+\conj\sigma g$, $f=\kappa g-\sigma h$ is right, and the part $\ii\,\ImPart(y_0)\delta_0$ is carried along on both sides, so $Q$ is onto all of $\ell^2(\NN)\oplus\ell^2(\NN)$. $Q(Bx,0)=(x,0)$ for $x\in\MajSp J$, with the first argument periodic and the first value antiperiodic.
- **The antilinear part, ⟨1⟩14–⟨1⟩17.** I derived the functions of $\delta_n$ and $\ii\delta_n$ and all four blocks again. Only coefficients at $n+i\ge1$ and $n+i+1\ge1$ occur. The row of the coordinate $0$ has the factor $1$ and is covered, because $y_0$ and $y'_0$ are real in ⟨1⟩3. The column of $(\delta_0,0)$ is not covered by the formula and need not be: it is one vector. Its value is $\norm{D_Q(\delta_0,0)}^2=2-2\hat\kappa(0)$. The complex basis contains $\delta_0$ but not $\ii\delta_0$, so there is no other exceptional term. The bound $8C^2\sum_i(n+i+1)^{-4}$ holds for each column. The hypotheses of `oscillatory-fourier.bound` hold with $\varphi(t)=t$, $B=0$, $q=0$, $r=N$.
- **⟨1⟩19.** $\RePart\ip{D_Pz}w=\RePart\ip z{D_Qw}$ is right with both signs. The Bessel inequality needs only that the $v_n$ are real orthonormal, and the factor $2$ comes from $D_Q(\ii E_k)=-\ii D_QE_k$. For Lean: with sums in $[0,\infty]$ the Bessel inequality can be used as it stands, so $(v_n)$ need not be extended to a real Hilbert basis as the remark proposes.
- **⟨1⟩20–⟨1⟩24.** The identity $(\ii Bg_n-Bg'_n,0)=\ii D_P(g_n,0)+P(\ii g_n-g'_n,0)$ is right, and it needs $g_n,g'_n\in\MajSp J$, which holds. The hypotheses of `absorption` hold for both families, including orthogonality of $Bg_m$ and $Bg'_n$ for all $m,n$. On $\MajSp I$ the composition is $x\mapsto(x,0)\mapsto(Bx,0)\mapsto Bx$. `symm` is used for $Q$ and $T'$, which are onto, `comp` twice with matching bases, and `basis` for the bounded map $S$. All targets are complete. `basis` and `symm` are stated with sums in $[0,\infty]$, `comp` and `absorption` with `Summable`, which is the same for squares of norms.
- **The unitary, ⟨1⟩25–⟨1⟩27.** In the odd case $U'=Uc(e)$ changes the sign of each $c(x)$, $x\in\MajSp I$, and the two signs cancel. $P_2$ is $-1$ on $Ujz$ and $+1$ on $U'jz=c_2(Se)Ujz$. `even_or_odd` asks for an implemented isometry onto, and $U'c(f)=c_2(Srf)U'$ with $r^2=\one$ supplies it. The second alternative for $U'$ would give $j=0$, but $\Omega\ne0$ lies in the range of $j$. In ⟨1⟩27 $U'jW=j_2$ gives the claim.
- **Cited outputs.** The types of all cited inputs are the types of the outputs of their modules, compared by a script. All are verified except ramond-one-particle, which is accepted but not yet verified in the merge that is under way in this worktree. Its two outputs are unchanged there. So this result rests on `function` and `cut` of that module.
- **Numerical check** (grid of 8192 points, 1024 coordinates, own code, straight from the definitions of the two kinds of vectors).
  - For $(p,q)=(0.1,0.6)$ and $(0,0.85)$ the columns of $D_Q$ for $n<256$ agree with ⟨1⟩15 and ⟨1⟩16 up to $3\cdot10^{-16}$, and the column of $(\delta_0,0)$ has the squared norm $2-2\hat\kappa(0)$.
  - The sums at the cutoffs 8, 16, 32, 64, 128, 256 are 3.226666, 3.227821, 3.227831, 3.227831, 3.227831, 3.227831 for the first arc, and 4.298940, 4.508153, 4.532846, 4.533352, 4.533354, 4.533354 for the second.
  - Control with a jump ($\kappa=0$, $\abs\sigma=1$): 4.499633, 5.074784, 5.643157, 6.208331, 6.772257, 7.336851. This grows by about 0.565 with every doubling, that is like the logarithm of the cutoff.
  - $Q(Bx,0)=(x,0)$ up to $2\cdot10^{-16}$ for a smooth bump $x$ in $J$, for $a=0$ and $(b,c)=(0,0.6)$, $(0.3,1)$, $(0.2,0.7)$, $(0,0.98)$. The first, second and fourth have $\TurnPt a$ as an endpoint of $I$.
  - For pairs made from a bump by multiplication with $\cos2\pi Nt$ and $\sin2\pi Nt$, $\norm{\ii g-g'}$ and $\norm{\ii Bg-Bg'}$ agree up to $2\cdot10^{-4}$ and go to $0$ together, as ⟨1⟩22 says.

## Addendum: even_localisation

Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). Date: 2026-12-23. Read at 76168fd7: the new output, ⟨1⟩25–⟨1⟩28, the remark and the last paragraph of `prose.tex`. Steps ⟨1⟩1–⟨1⟩24 were read only where the new steps cite them.

Verdict: ACCEPT

### Findings

1. **nit**, `prose.tex`, last paragraph. The displayed argument above it is written with $y=Sx$ and $y'=Sx'$, which are the cut vectors. Say that $Sx$ and $Sx'$ take the place of $y$ and $y'$ in the general case. The paragraph is right.

No blocker, major or minor.

### Checked

- **The statement is true, and the text and the Lean type say the same.** In the text $K$ is `H₂`.
  - Completeness: $h$ and $h_2$ are only inner product spaces in the type. The Hilbert basis makes $h$ complete, and $S$ then makes $h_2$ complete, so nothing is missing. $F,F_2,H,H_2$ are complete, as the cited outputs ask. The index set of the basis is any type, as in `shale-stinespring.exists`.
  - The sum is asked for one basis, which is all that `shale-stinespring.exists` needs. In Lean it is `Summable`, for squares of norms the same as a finite sum.
  - $h=0$ is excluded by $\norm g=1$. $H$ and $K$ are never $0$, because the vacuum lies in the range of the even part. For empty $X$ the statement says that $H$ and $K$ are unitarily equivalent, and $V$ gives that.
  - $\RePart\ip gx$ is symmetric, so it does not matter which variable is conjugate linear.
  - The hypothesis on $g$ is needed. For $h=h_2=\CC$, $Sz=\conj z$ and $X=h$, the products $c(1)c(\ii)$ and $c_2(1)c_2(-\ii)$ act on the one-dimensional even parts as $\ii$ and $-\ii$, so there is no $W$.
- **⟨1⟩25, ⟨1⟩26.** Derived again.
  - `shale-stinespring.exists` is used with $R=S$ and the given basis.
  - `even_or_odd` is used twice, with $R=S$ and with $R=Sr$. It needs no sum for $R$, so nothing about the antilinear part of $Sr$ is missing. $K$ is its $H_2$.
  - $r$ is real-linear, $r^2=\one$ and $\norm{rf}=\norm f$ by $\norm g=1$. $c(g)c(f)=c(rf)c(g)$ uses $c(g)^2=\one$. The sign of $P_2$ on $U'jz$ is right.
  - The second alternative for $U'$ would give $j=0$, but $\Omega=P\Omega$ is in the range of $j$.
- **⟨1⟩27.** $U'jW=j_2$ and the injectivity of $U'$ give the claim, with $W$ from $K$ to $H$.
- **⟨1⟩28.** `unitary` is proved completely. Its statement is unchanged against 8d40e4be, in the interface and in `lamport.tex`. `pairs` for $\NetArcCompl I$ and $\varepsilon=1$ gives $g$ with $\norm g=1$, and `arc_compl` gives $\RePart\ip gx=0$ on $\MajSp I$. ⟨1⟩24 gives the finite sum over $(\delta_n)$, and $Sx=y$, $Sx'=y'$.
- **Step numbers.** All citations in ⟨1⟩25–⟨1⟩28, in both QED steps and in the remark point to the right steps after the renumbering. No $e$ for the unit vector is left in `lamport.tex`, so it does not clash with $(e_i)$.
- **By script.** The types of all cited module inputs are the types of the outputs of their modules, and all of these modules are verified now. This includes ramond-one-particle, which was only accepted at the time of the first part of this review. The three statements in `lamport.tex` are those of the interface. The three types stand literally in the Lean file at 76168fd7. I did not run `lake`, so I do not report on the build. `db.py check` is ok.
- **Numerical check** (own code, $h=h_2=\CC^n$, $n=1,2,3$, Jordan–Wigner fields, a random real orthogonal $S$ of each determinant, a random $g$, 20 random pairs in $\rperp{(\RR g)}$ each). For determinant $1$ the implementer is even, for $-1$ it is odd. With $U'$ and $W$ as in the proof the identity holds up to $3\cdot10^{-14}$ in all six cases. In the odd cases the same $W$ fails for vectors that are not orthogonal to $g$, with errors from $4$ to $29$.
