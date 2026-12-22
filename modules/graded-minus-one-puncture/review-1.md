# Review 1 of graded-minus-one-puncture

Reviewer: GPT-6.2 Sol (high). Prover: unspecified in the module interface. 2026-12-22.
Verdict: ACCEPT

## Findings

1. **minor**, opening of the proof and step ⟨1⟩1. The graded matrix description is already registered as `graded-matrix`. Declare and cite it, then replace the local term “monomial” with the formula $x\mapsto k(x)\varepsilon(x)$.

## Checked

- The statements agree with the interface. In `puncture` the underlying object can be definitionally `GradedHilb.point (-1)`. In `data`, any family on `Option Unit` with its `none` entry equal to `Puncture.unit` is exactly the unit followed by its one listed puncture, with spin $1/2$ on the listed entry. `charged-letters.exists_site` supplies the entire `Center.UnitSite` structure and generation for its underlying object. Its additional power-one conclusion can be dropped. The use of `minus-one-matching.matching` supplies precisely the family condition.
- The source and destination of the swap $(v,x)\mapsto(x,v)$ have the same degree in $\mathbb Z^\times=\{1,-1\}$. Its adjoint is the reverse swap with the same real sign, and both composite signs square to one. For a matrix entry of a graded morphism the degrees of its two indices agree whenever the entry is nonzero, so the signs agree in the naturality square. With an empty basis, the relevant entry equations are vacuous and the unique maps compose to the identity of the zero object.
- Read in execution order, Mathlib's `HalfBraiding.monoidal` first unassociates, moves $v$ past $x$, reassociates, moves $v$ past $y$, and unassociates again. Starting at $(v,(x,y))$ this gives $((x,y),v)$ with coefficient $\deg x\deg y=\deg(x,y)$. This is precisely ⟨1⟩5. At the unit the sign is $1$ and the map is the canonical unitor comparison.
- For the chosen self-dual pairing, the coevaluation is $u$ and the evaluation is $u^\dagger$, each of coefficient one. In the first `ExactPairing` equation the source basis element $(v,*)$ goes to $(*,v)$, and in the second $(*,v)$ goes to $(v,*)$, with coefficient one throughout. Every endomorphism of $a$ is a scalar matrix, so both sides of `IsStandard.trace_eq` on a matrix with entry $c$ are the unit endomorphism with entry $c$. The identity of $a$ has entry one, and scalarity also holds for the underlying maps of centre endomorphisms.
- In `inverseTwist_def`, the right unitor inverse, insertion of the adjoint evaluation $u$, and inverse associator give $((v,v),v)$ with coefficient one. The half-braiding at the chosen dual applies to the first two factors and contributes exactly one factor of $-1$. Evaluation and the left unitor return the basis vector with that coefficient. The resulting inverse twist is $-1_a$.
