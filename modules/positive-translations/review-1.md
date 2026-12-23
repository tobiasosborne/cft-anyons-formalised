# Review 1 of positive-translations
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (xhigh). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, step <1>14, <2>2: "For `r ∈ [0,1]` the function `r ↦ F_n'(c+rh)`" uses `r` as a point and as the variable. Write "On `[0,1]` the function `r ↦ F_n'(c+rh)` has the derivative ...".

No blocker, major or minor.

## Checked
- Statement against the Lean type. They agree: continuous orbits on PSL with the quotient topology, `HasPositiveRotationEnergy`, and `T(a) = U(mobiusTranslate a)`. `HasUpperExtension` is not on `main` yet.
  I read it on `t3/positive-translations`: `S` on all of ℂ, `S a = T a`, `‖S z‖ ≤ 1` for `0 ≤ Im z`, and `DiffContOnCl` on `{0 < Im z}`. This is the database text, because the closure of the open half-plane is the closed one.
  The input type of `dense` is the output type of `rotation-weights`, and standard-net-duality declares the type of `main` as it is here.
- Signs and half-plane, independently of the proof. The database rotation multiplies the Cayley coordinate `(1+ix)/(1-ix)` by `e^{iθ}` (numerically at two points and two angles). In the model `(U(g)f)(x) = (cx+d)^{-2} f(g⁻¹x)`,
  with a, b, c, d the entries of `g⁻¹`, `f = (x-i)^{-2}` has weight +1 and `(x+i)^{-2}` has weight -1. `T(a)f(x) = (x-a-i)^{-2}` is holomorphic in `a` exactly on the upper side (the pole is `a = x-i`), so positive weights
  belong to the upper half-plane. In the same model the Poisson average of the orbit of `f` equals `f(x-z)` at `z = 0.7+0.9i`. For weight -1 it equals the value at `conj z`, so it is not holomorphic: positivity is really used, and in the right direction.
- <1>1, <1>2: the matrices, also numerically. An element that fixes ∞, 0 and 1 is ±1. The upper right entry is `e^{n/2} sin θ e^{n/2}`.
- <1>3 to <1>5: the matrices converge entry by entry in the group of determinant one, and the quotient map is continuous, so `γ_n(u) → τ_u` in PSL. No choice of sign or lift is needed, because the convergent representatives are explicit.
  For the operators only continuity of the orbit maps is used, so the convergence is strong and not in norm, which is all that is claimed. `u = 0` is covered.
- <1>6, <1>7: `γ_n(u)δ_n = δ_n R(2ue^{-n})`, so `m = 2ke^{-n} ≥ 0` (the identity also numerically in the model). The total set depends on `n`, but `n` is fixed in <1>7 and in <1>15. It is the image under one unitary
  of a dense span that does not depend on `n`. No uniformity in `n` is claimed, and none is needed, because the second limit uses only the bound `‖ξ‖`.
- <1>8, <1>9: Fubini has the dominating function `e^{-ε|t|}e^{-|x|}`. The substitution gives `2/(1+v²)`, both sides are dominated by `2/(1+·²)`, and the factor is 2π on both sides. The formula is even in `s`; numerically right at s = 0, 0.5, -1.3, 4.
- <1>10 to <1>13: the integrand is continuous with norm at most `C p(t)`, for every `z ∈ ℂ`. At `Im z = 0` it is `p(t)w(a)`, so the boundary value is exact and not a limit. Continuity up to the real line and across it is
  dominated convergence, which works at `y = 0` because the average is written with the fixed density `p(t)` and not with the kernel of width `y`. In <1>13 `s = my ≥ 0` needs both `m ≥ 0` and `y ≥ 0`.
- <1>14: a closed disc of radius `R` about `u` with `|u-c| < R` lies in the closed disc of radius `2R` about `c`, so the cited estimate applies with `n = 2` and gives `2C/R²`. Its function is defined on ℂ; extend `F_n` by 0 outside `O`.
  Both mean value estimates, the Cauchy sequence (`2B|h| + ε/2 ≤ ε`) and the limit are right. Only completeness of `H` is used. Local boundedness would be enough.
- <1>15: linear combinations stay holomorphic. The passage to all vectors has the bound `sup_j ‖ξ_j‖` and pointwise error `‖ξ_j-ξ‖`. <1>18: the passage in `n` has the bound `‖ξ‖`. Both meet the hypotheses of <1>14 on the open upper half-plane.
- <1>16: linearity and the bound 1 hold for every `z ∈ ℂ`, so `S(z)` is a bounded operator also for `Im z < 0`, where the definition asks for a value and nothing else. There `S(z) = S(conj z)`, as `p` is even, which confirms the remark.
- `H = 0`: all steps hold, `D_n = 0` is dense, and `‖S(z)‖ = 0 ≤ 1`. Trivial `U`: only weight 0, `S(z) = 1`.
- No cycle among the steps. Every cited definition, the module output and the truth (blessed) are declared inputs. Dominated convergence and the mean value inequality are used by name without a truth, as in accepted
  modules (averaged-probes, band-heat). Fubini's theorem is used in the same way; I found no accepted module that names it, but it is of the same kind and its hypothesis is checked in the step.
- The prose is the same argument with the same constants. Its remark that `m < 0` gives `e^{im conj z}` is right.
