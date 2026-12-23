# Review 1 of squeezed-heat
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, interface: the `statement` in `module.toml` writes `T(a)` for the translations in the group, while the proof uses `T(z)` for the operators of the extension and `τ_a` for the translations. The statement in `lamport.tex` has `τ_a`.
   Use `τ_a` in the interface too.
2. **nit**, (e) against the Lean form: `∀ {ι : Type*}` stands inside the existential, so its universe is a parameter of the theorem and is fixed at each use. (e) speaks of all orthonormal bases. The proof gives one `S, X₁, X₂` for all universes,
   so nothing is lost in content. A consumer must take all its bases in one universe for one choice of `S, X₁, X₂`. For the Lean prover: the basis of <1>11 is indexed by a sigma type of `Fin`s, in `Type`, so <1>12 is needed between
   different universes. `ContinuousLinearMap.tsum_eNorm_apply_sq_eq` allows this.

No blocker, major or minor.

## Checked
- Statement against Lean. From the hypotheses on, the output type in `module.toml` is the text on `t3/split-from-trace-class` word for word (compared by script). The three input types are the output types of the cited modules, which are `verified`.
  The closure of the open strip is the closed strip, so `DiffContOnCl` is (c). The bound in Lean is on the closed strip, as in (b). `-l⁻¹` and the bracketing of `k` agree with `h(c₁,l₁)h(c₂,l₂)`. Every cited entry is a declared input.
- Matrices and signs. `mobiusRot θ` has the rows `(cos θ/2, sin θ/2)`, `(-sin θ/2, cos θ/2)`, so `mobiusRot π` is `(0,1),(-1,0)`. By hand, and numerically at 300 random parameters with the matrices of `MobiusAction.lean`, up to sign, with error below 3e-13:
  `τ'_a = [1,0;-a,1]`; `R(2r) = τ_{tan(r/2)} τ'_{sin r} τ_{tan(r/2)}` for `|r| < 3`, and the same at `r = iσ`; `δ_t τ'_a δ_{-t} = τ'_{e^{-t}a}`; the product of (a); the product of (d) at `t + iπ/2`.
- <1>1: an element that fixes `∞`, `0`, `1` is `±1`, which is the unit in PSL.
- <1>4: on the arc `Re(ε+iz)² = (ε-y)² - x² = -2y(ε-y) ≤ 0`, on the axis it is `(ε-y)² > 0`. The corners `±ε` belong to the arc case, so `g = 0` is not needed there. `C` is a maximum over a compact set, and no global bound on `g` is used.
  In every use the point `iy` has `y < ε` (`ε = x+1`, `y+1`, or `1` with `σ < 1`).
- <1>5: the product rule needs only the uniform bound 1 and strong continuity, no joint norm continuity. The set `O` is open in every use.
- <1>7: two steps, first a real second argument, then a complex one. The order of the factors is right, and commutativity is not assumed.
- <1>8: with the inner product linear in the second argument, `⟨T(-z̄)η,ξ⟩ = conj f(-z̄)`, `f(z) = ⟨ξ,T(z)η⟩`. This has the complex derivative `-conj f'(-z̄)`, so it is holomorphic and not antiholomorphic. On the real line `T(-a) = T(a)*`.
  `iy` is fixed by the reflection, which gives self-adjointness.
- <1>9: both signs. The second formula uses `δ_t R(π) = R(π) δ_{-t}` and `R(-π) δ_{-t} = δ_t R(-π)`, both right.
- <1>10: `Im tan(z/2) = sinh y/(cos x + cosh y)` and `Im sin z = cos x sinh y`, positive for `|z| ≤ 1`, `y > 0`. At real `r` the product is `U(R(2r))`, which is `e^{2inr}` on the weight `n`, and at `iσ` it is `e^{-2nσ}`. This is decay, as positive energy requires.
  The equation is claimed for vectors of a weight space only. The definition of the weight space gives exactly what is used, for all real angles.
- <1>11: finite dimension is a separate field of `HasTraceClassRotationHeat`, so the `finrank` in the sum is the true dimension. Negative weights are excluded by `rotation-weights.dense`, which uses `hU`. Orthogonality: `e^{i(n-m)π/(n-m)} = -1`.
- <1>12 to <1>14: `Z*Z = T(iα)T'(iβ)T(iα)` for `Z = T'(iβ/2)T(iα)`, in this order, and `‖Zf_j‖² = e^{-2m(j)σ}`. This is the partition function at `t = 2σ`, and the hypothesis is for every `t > 0`. In `V = T'(i(q-β/2)) Z T(i(p-α))` both outer parameters
  are at least 0, so both factors are contractions. The sums are in `[0,∞]`, and `B = 0` causes no trouble.
- <1>19, which operators: `V = T'(iq)T(ip)`, and `X_j = T(ic_j)T'(i/l_j) = V*`. (e) claims `X₁` and `X₂*`, which are `V*` for `(c₁,1/l₁)` and `V` for `(c₂,1/l₂)`. Both are given by <1>14. All four of `X₁`, `X₁*`, `X₂`, `X₂*` are in fact Hilbert–Schmidt.
- <1>15 to <1>18: `Im(-e^{-z}/l) = l⁻¹e^{-x} sin y ≥ 0`. At `z = t+iπ/2`, `e^z = ie^t` and `-e^{-z} = ie^{-t}`. The factors `U(δ_{-t})U(δ_t)` between neighbours cancel. The upper line of the strip maps into the open half-plane, so nothing is lost there.
- An example that is not trivial. In the holomorphic discrete series of lowest weight 1 and 2 (matrices in the weight basis, cut at 40), with the weights `k, k+1, ...` in the sign of the database: `T(ic)` and `T'(i/l)` are self-adjoint with norm below 1,
  their product is the operator of the product matrix, and <1>10 holds to 1e-16 on the first 12 weights. The sum `Σ‖X e_i‖²` is stable to 1e-6 between cut 20 and cut 40, for three pairs `(c,l)`. For `T(ic)` alone the sum grows with the cut, so the pair of factors is needed.
  With `c < 0` the entries blow up, so the half-plane is the right one. The hypotheses hold there (all dimensions are at most 1), so the statement is not vacuous.
- Degenerate cases: for `U = 1` on a finite-dimensional space `S = X₁ = X₂ = 1`. For `U = 1` on an infinite-dimensional space the hypothesis on the heat fails, as it must. `H = 0`: all bases are empty.
- The maximum principle and Parseval's identity for an infinite basis are used by name without a truth, as in accepted modules (reeh-schlieder, fock-dgamma). In Lean they are Mathlib's `norm_le_of_forall_mem_frontier_norm_le` and `ForMathlib/HilbertSchmidtSum`.
- The prose is the same argument with the same constants. The remark for Lean on the private lemmas of `UpperHalfPlaneUniqueness` is right: they use the bound only on the frontier of the half disc and for `0 ≤ C`.
