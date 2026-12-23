# Review 1 of arc-algebra-factor
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, step <1>1, <2>1: a real matrix that fixes every line is scalar, but the step does not say why a scalar matrix is the unit. Add "so it is `±1`, which is `1` in the quotient" with `\dref{net-mobius-group}`.
   That input was added to the interface and is cited nowhere in the proof, so this is also its place.

No blocker, major or minor.

## Checked
- Statement against the Lean form on `t3/split-from-trace-class`: `{A}`, `HasUniqueVacuum`, `I`, `z ∈ A.algebras I`, `z ∈ (A.algebras I).commutant`, `∃ c : ℂ, z = c • 1`. It is the type of the interface word for word, and the statement of the Lamport proof says the same.
  The Lean proof there is still `sorry`. The input types are the output types of the four cited modules word for word.
- Truth and content. The one hypothesis, `HasUniqueVacuum`, is that every invariant vector is a multiple of `Ω`, as the proof uses it. It is satisfiable: the trivial net on ℂ (`trivialMobiusNet_hasUniqueVacuum`), and the even part of the real free fermion
  in `conformal-net-example` (verified). `H = 0` does not occur, because `‖Ω‖ = 1`.
- The counterexample of the remark, axiom by axiom: diagonal algebra on ℂ² for every arc, `U = 1`, `Ω = (1,1)/√2`. Locality holds because the algebra is commutative, covariance is trivial, a vector of negative weight is 0,
  and `Ω` is cyclic. Every vector is invariant, so uniqueness fails, and the centre is the whole algebra. So the hypothesis is needed.
- Signs. `mobiusRot θ` has the rows (cos θ/2, sin θ/2), (-sin θ/2, cos θ/2), so `R(π)` = (0,1; -1,0), `R(-π)` = (0,-1; 1,0), and the product is 1 in both orders, already for the matrices. `mobiusTranslate a` = (1,a; 0,1).
  `τ'_a = R(π)τ_aR(-π)` = (1,0; -a,1), which is `x ↦ x/(1-ax)` (also numerically for a = ±2, ±1/2, 0). It maps (0,∞) into itself exactly for `a ≤ 0`, as `conj_translate_le` says with `τ'_{-a}`, `a ≥ 0`. The family in `generate` is `τ'_a`, letter for letter.
- <1>2 for both signs of `a`: for `τ` and `a < 0` the inverse `τ_{-a}` maps into `I_0`; for `τ'` and `a ≥ 0` the inverse `τ'_{-a}` does, and for `a < 0` it is `τ'_a = τ'_{-b}` with `b = -a > 0`.
- <1>3: `S'` meets the three clauses of `HasUpperExtension`: values on ℝ, norm at most 1 on the closed half-plane, `DiffContOnCl` of the orbits, for the orbit of `U(R(-π))ξ` under a fixed bounded operator. The extension keeps the sign of the parameter,
  so `τ'` is extended to the same half-plane as `τ`, although it shrinks `I_0` for the other sign of `a`. This does no harm, because <1>4 gives a real value for every real `a`.
- <1>4: `x = U(h)zU(h)^{-1}` lies in `A(hI_0)` by covariance and in `A(I_0)` by monotonicity. It commutes with `z` because `z` is in the commutant; locality is not used. The chain of inner products is right with the first slot conjugate linear.
  If only `g^{-1}` maps `I_0` into itself, `⟨v,U(g)v⟩` is the conjugate of the real number `⟨v,U(g^{-1})v⟩`. This covers negative parameters of `τ` and positive ones of `τ'`.
- <1>5 against the exact hypotheses of `two-sided-strip.constant`: `DiffContOnCl` on `{0 < Im}` (the functional `⟨v,·⟩` is complex linear in the second slot, so `f` is holomorphic and not antiholomorphic), the bound `‖v‖²` for all `0 ≤ Im z`, and `(f a).im = 0`
  for every real `a`, not only for one sign. All hold. The conclusion is used at `z = a`, where `Im z = 0` is allowed. `f(0) = ‖v‖²` needs `g_0 = 1`, which is a hypothesis of the step and holds by <1>1.
  The step does not use that `g` is a one-parameter group. No spectral theorem and no convergence for large parameters is hidden in it.
- That output is true (reflection and Liouville). Its own module is `draft` and not accepted at this date. I read its proof of `constant` only as a check on the statement, not as a review.
- <1>6: the stabiliser of a vector is a subgroup, and `generate` applies.
- <1>7: `toCircleNet` keeps `algebras` and `vacuum` by definition, so the second half of `HasCyclicSeparatingVacuum` at `I_0` is the statement used for `z - c1 ∈ A(I_0)`. `cyclic_separating` has no hypothesis besides the net. In particular it needs neither
  uniqueness nor a dimension, and it does not rest on this module, so there is no circle.
- <1>8: `z_2` is self-adjoint and `z_1 + i z_2 = z`. The commutant is closed under adjoints because `A(I_0)` is.
- <1>9: covariance is an equality of sets, `U(g)·U(g⁻¹)` applied to `A(I)` equals `A(gI)`. <2>2 uses the inclusion of `A(I)` in the image and <2>3 the other one, so the equality is really needed and is there. `U(g⁻¹) = U(g)^{-1}`, since `U` is a homomorphism.
- The remark is right: uniqueness enters only in <1>7, and locality only through Reeh–Schlieder.
- All notation is that of `tex/macros.tex`. Every cited entry is a declared input. The prose is the same argument.
