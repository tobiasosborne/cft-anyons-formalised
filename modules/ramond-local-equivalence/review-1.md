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
