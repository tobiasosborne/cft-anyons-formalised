# Review 1 of rotation-weights
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, prose, paragraph "Density": the density of the trigonometric polynomials is used by name only. Cite `\tref{mathlib-fourier-dense}` there, as step <1>5 does.

For the Lean prover, not findings: `mobiusRot_add`, `mobiusRot_periodic` and `continuous_mobiusRot` in `Defs/MobiusAction.lean` give all of <1>1 that concerns
the matrices. In `heat` the hypothesis `h₀` is at the integer `0`, while the family over ℕ is at `((0 : ℕ) : ℤ)`, so a cast is needed for the basis of weight 0.

## Checked
- Statements against the Lean types. The three outputs say the same as the types. `inner ℂ η (U ξ)` is linear in ξ, as in the text. The kernel `exp(-(nθi))` is the text's. The character `exp(nθi)` is
  the same in `HasPositiveRotationEnergy`, in the Lean form of `rotationWeightSpace`, and, up to the order of the factors, in `majorana-heat.diagonal`.
- `HasTraceClassRotationHeat` asks for finite dimension separately, so the value 0 of `finrank` on an infinite-dimensional space does no harm.
- Signs. The integral of `e^{-inθ}V(θ)ξ` lies in the weight space of `+n`, so negative energy excludes exactly the coefficients with n < 0. With the opposite sign `negative` would be false.
- Degenerate cases. H = 0: `negative` and `dense` are trivial, and `heat` is empty, because Ω has norm one. H = ℂ with trivial U: the weight space of 0 is H, the others vanish, X = 1, and all fields of
  `NetDynamics` hold. Trivial U on H of dimension at least 2: `dense` holds, and `heat` is excluded by the hypothesis on the weight 0. Vanishing weight spaces for n ≥ 1 give empty bases, and <1>9, <1>12 and <1>15 allow for them.
- The hypothesis on the weight 0 is needed: `NetDynamics` asks for a fixed space of X equal to the line of Ω. Continuity is needed for the integrals and for `dense`.
- <1>1. `R(α)R(θ) = R(α+θ)` and `R(2π) = -1` by symbolic computation.
- <1>2 and <1>3, re-derived, with the shift of the interval. <1>5, re-derived: the conjugate of p has the frequencies `-n`, which match the hypothesis for all n in ℤ, and the bound tends to 0 because the integral of |f| is
  finite. The Mathlib source confirms `fourier n x = exp(2πi n x / T)` and `span_fourier_closure_eq_top`, and for T = 2π this is `e^{inx}`.
- <1>6 and <1>7: every coefficient of `⟨η, V(θ)η⟩` vanishes, for n ≥ 0 by orthogonality and for n < 0 by `negative`. <1>8: `(m-n)θ = π`, sign -1.
- <1>9 to <1>14: each hypothesis of `majorana-heat.diagonal` (Hilbert basis, E ≥ 0, E = 0 only at o, summability for every t > 0, the action of the unitaries) is met by the step cited. The type of the input is that of
  the verified theorem `exists_heat_of_hilbertBasis`, compared line by line. The rescaling `x ↦ 2πx` and the time t of `stripUnitary` agree with it.
- <1>15: a finite expansion in the orthonormal basis, with the inner product conjugate linear in the first slot.
