# Review 1 of mobius-cover
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
No blocker, major or minor.

1. **nit**, steps <1>7 and <1>8: that the pairs form a group (the product and the inverse stay in $G$) is shown here but not
   said. <1>10 and the word "group" rest on it. One clause at the end of <1>8 would do. In Lean it is part of the
   definition `mobiusCover`, so nothing is needed there.
2. **nit**, for the Lean prover: `mobiusCover` takes its functions from `CircleDeg1Liftˣ`, which are monotone maps with a
   two-sided inverse. This is the set $\{f\in L(g)\}$ of the proof by <1>8, and <1>8 <2>1 supplies the inverse directly.
   <1>4 and <1>5 can be stated for `CircleDeg1Lift`.

## Checked
**Statements.** The types of the four outputs are the approved ones of `scratch/law/G11/Statements.lean`
(`toMobius_surjective_and_ker`, `commute_rot_int`, `closure_rot_dilation`, `isPerfect`), word for word. The prose
statements say the same, and the statement in `lamport.tex` is that of the interface. The database definitions agree with
the Lean definitions there: the vector $(\sin\pi t,\cos\pi t)$, $r>0$, the rows of the rotation, and
$\operatorname{diag}(e^{s/2},e^{-s/2})$ with $f(0)=0$. Mathlib's `Group.IsPerfect` is `commutator G = ⊤`, the algebraic
commutator subgroup, and that is what <1>28 proves. There is no upstream row to compare with.

**Every step was re-derived.** The points asked for:

1. *Existence, <1>6 and <1>8.* $r\sigma\sin\pi(\varphi-u_0)=[gv(\tau),gv(t_0)]=\sin\pi(\tau-t_0)>0$ has the right sign, and
   with $\varphi-u_0\in[-1,1)$ it gives $(0,1)$. Monotonicity across the fundamental intervals holds by the range of
   $\varphi$. The sign $(-1)^n$ occurs on both sides, so $r>0$ is kept. Bijectivity comes from a lift of $g^{-1}$ and
   uniqueness, without a circle.
2. *Uniqueness, <1>4.* Both values lie in an interval of length one and differ by an even integer. This uses $r>0$
   (<1>2) and monotonicity only, no continuity.
3. *Kernel, <1>12 and <1>13.* The centre is $\pm1$. The parity is right: $K_e$ with $e\in\{0,1\}$ has the lifts
   $t+e+2m$, so $1$ has the even shifts and $-1$ the odd ones, and all $\rho(n)$ occur.
4. *generated, <1>16 and <1>17.* $h(1/2)=-h(0)$, and $\alpha\beta=1$ with the right orientation, so both are positive.
   $K_{-u}gK_t=\operatorname{diag}(\beta,\alpha)$ with $\beta=e^{s/2}$, as in the interface. The remaining shift $2m$ is a
   rotation with the matrix $1$.
5. *perfect, <1>19 to <1>28.* The conjugation by the half turn gives $d(-s)$ with the lift that fixes $0$, because
   $\delta(-1/2)=-1/2$. The relations of $n_\pm$ with $d(s)$ hold for the lifts, because all functions involved fix $1/2$
   or $0$. In <1>26, $f(1/2)\in[-1/2,3/2]$ and $1/2+x\in(-1/2,3/2)$, so $\lvert2m\rvert<2$ and $m=0$: there is no extra
   turn. The full turn is $\rho(1/2)^2$, a product of six commutators.

**Computation**, own script `scratch/mobius-cover-review/check.py`. The lifts are found by following the angle along the
one-parameter groups from the identity, not by the fixed points that the proof uses.

- The identities of <1>21, <1>22, <1>24, <1>25: matrices and functions agree to $10^{-13}$, for three values each of $s$ and $b$.
- <1>26 for eight values of $x$ from $-0.97$ to $0.97$: matrices and functions agree to $10^{-13}$, so $m=0$.
- The explicit product of six commutators for $x=1/2$ taken twice has the matrix $-1$ and shifts every tested point by
  $+1.000000000$. So one full turn is in the commutator subgroup.
- <1>16 and <1>17 for about 2000 random matrices: a zero of $h$ in $[0,1/2]$, $\beta>0$, $\alpha\beta=1$, and
  $g=K_u\operatorname{diag}(\beta,\alpha)K_{-t}$, without a failure.

The proof uses only the five declared definitions, no literature truth. The prose proof follows the same argument.
