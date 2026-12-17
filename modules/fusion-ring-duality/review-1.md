# Review 1 of fusion-ring-duality

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, interface types `coeff_triple` and `dual_anti`. The variables $x,y,w$ and $X,Y$ are not quantified in the types, unlike in `frobenius_right`. Add `∀`. `dual_anti` bundles three facts under the Lean name `dualMap_mul`; three declarations (`dualMap_mul`, `dualMap_one`, `dualMap_dualMap`) would follow Mathlib style.

## Checked

- **Definitions.** Compared `fusion-ring` with EGNO Def. 3.1.1, 3.1.3 and 3.1.7 in the authors' PDF (egnobookfinal.pdf). Based ring = $\mathbb Z_+$-basis, involution inducing an anti-involution of the ring, and $\tau(b_ib_j)=\delta_{i,j^*}$; fusion ring = unital based ring of finite rank. With $1=b_{\mathsf 1}$, EGNO's $\tau$ is the coefficient of $b_{\mathsf 1}$, so axioms (i)–(iii) are exactly these. `fusion-coefficient` and `fusion-dual-map` are the standard notions. Nothing is vacuous: $\mathbb Z$, group rings and the Haagerup ring satisfy the axioms. The label set is nonempty because it contains the unit label.
- **Every step re-derived.** The two places where an index slip is likely are correct: $\tau(b_y b_{w^\vee}b_x)=N_{y,w^\vee}^{x^\vee}$ and axiom (iii) gives $N_{w,y^\vee}^{x}$; $\tau(b_{w^\vee}b_xb_y)=N_{w^\vee,x}^{y^\vee}$ and axiom (iii) gives $N_{x^\vee,w}^{y}$. The trace property $\tau(AB)=\tau(BA)$ uses only axiom (ii) and involutivity. Commutativity is nowhere used.
- **Against the source.** `frobenius_right` is the identity $N_{xy}^w=N_{w\bar y}^x$ used in kinematics.md, Theorem B (i).
- **Computed.** All axioms and the outputs `coeff_triple`, `frobenius_right` and `frobenius_left` hold for every label triple of $\mathbb Z[S_3]$ and the Haagerup ring (both non-commutative), $\mathbb Z[\mathbb Z/3]$ (non-trivial duality), Fibonacci and $\mathbb Z$.
- The Lamport file compiles against the shared preamble.
