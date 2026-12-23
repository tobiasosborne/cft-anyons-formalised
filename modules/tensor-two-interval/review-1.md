# Review 1 of tensor-two-interval
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

There is no upstream row. The statement was judged on its own.

## Findings
1. **nit**, remark after the proof: "The isometries are needed for the constant, not only for the existence of $G$" suggests that the
   existence needs them. It does not: a normal conditional expectation is completely positive, so $E_A\otimes\mathrm{id}$ exists
   without them. Say "The isometries are needed for the constant. The existence of $G$ does not need them, but
   tensor-expectation gives both at once."

## Checked
- **Statement.** True, and the Lean type says the same. `HasFiniteIndex` is an expectation with a constant $c>0$, for all bounded arcs with disjoint
  closures. The hypotheses are satisfiable (the even part of the fermion, and the trivial net on a line).
- **Which basis goes with which isometries.** In `tensor-expectation.both` the isometries of $N_1$ on $H$ are indexed by the basis of $K$ and those of $N_2$ on $K$ by
  the basis of $H$. <1>7 supplies exactly this, as do <1>5 (`right`, basis of $K$, $1\in N_A$) and <1>6 (`left`, basis of $H$, $1\in N_B$).
- **Isometries, <1>3.** `split-arc-algebras.isometries` needs a separable space, the split property and that *no* arc algebra is scalar. The first comes from
  clause (i) through `heat-separability`, the second is clause (v), the third is the dichotomy. $D(I_1)$ lies in the algebra of the two arcs. Infinite
  dimension follows from $s_0,s_1$ as written, and a basis indexed by $\mathbb N$ from separability.
- **Dichotomy, <1>2.** One scalar arc algebra makes all scalar (needs rotations and strong additivity, clauses (ii), (iii)). Haag duality then gives
  $B(L)=\mathbb C1$, and the rank-one operator $\eta\mapsto\langle\omega,\eta\rangle\xi$ gives $\xi=z\omega$, with the inner product linear in the second slot.
- **Lines.** One line, the other line, both: covered by <1>5, <1>6, <1>5. On a line $N=M$ for that factor, and the sum over one index is trivial.
- **Constant and normality.** Normality of the composed expectation is part of the output of `tensor-expectation.both`. The constant is $c_Ac_B$, which needs $c_B\ge0$; both are positive.
- **Remark.** For the normalised trace on $M_n$, $n=2,3$, computed: $E\otimes\mathrm{id}$ on the maximally entangled projection satisfies the inequality with $1/n^2$ and
  fails with $1/n$. So the warning is right.
- Every cited definition and input is declared and used.
