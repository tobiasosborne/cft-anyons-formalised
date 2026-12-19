# Review of the strip generator definitions

- Reviewed commit: `b8ce64c` on `t3/add-generator-definitions`, against `718157a`
- Author of the code: GPT-6.2 Sol. Reviewer: Claude Opus 5.5
- Source: E1 in cft-anyons `research/energy.md` at `213a115`

## Summary

There is no A finding. All seven definitions say what their database statements say for X injective with
0 ≤ X ≤ 1, and `StripSystem` states (M), (N) and (C_R) of E1. Every output of the three modules typechecks against
these definitions in the form its interface gives. There is one B finding: the lemmas that connect `generatorPower`
with `stripGenerator` are missing, and strip-limits needs them. The repair only adds lemmas.

## B

### B1. Nothing connects `generatorPower X 1` with `1 + stripGenerator X`

**Where.** `lean/CftAnyons/Defs/GeneratorPower.lean:32` has only the equality of domains, and
`lean/CftAnyons/Defs/StripGenerator.lean` has no apply or graph lemma. The entry `generator-power` in
`db/definitions/generators.toml` says "The API must contain the lemma for s = 1: the domain is that of stripGenerator X
and P x = x + stripGenerator X x". The second half does not exist, although the entry is now marked `project`.

**Evidence.** The modules use two forms of P. The field `norm_comm_le` of `StripSystem` writes P_i as `1 + gen i 0`,
which `gen_spec` ties to `stripGenerator`. The outputs `strip-generator-calculus.powers`, `strip-limits.heat_lifts` and
`strip-limits.kernels` write P as `generatorPower _ 1`. Step ⟨1⟩5 of strip-limits bounds ‖A_{i,p} x_i‖ by
c_{0,p}‖P_i x_i‖ from the first form and takes the limit of ‖P_i x_i‖ in the second. No declared output gives equality of
the two values: the clause of `powers` with `x + stripGenerator X ⟨x, hx⟩` is about membership only. The density
clause of `powers` (`(X ^ τ) v = (logResolvent X ^ s) v'`) likewise needs the graph of `generatorPower X s` before it
says anything about P^s. The example in `StripSystem.lean` already proves the apply lemma by hand for one operator
(`stripGenerator_halfStrip_apply`). strip-words, strip-commutators and strip-combinations will use both forms too.

**Smallest repair.** Add three lemmas to the `Defs` files. They are linear algebra and need only that
`logResolvent X` is injective, so no functional calculus enters. `strip-generator-calculus.basic` supplies that hypothesis.

```lean
theorem stripGenerator_graph (h : Function.Injective (logResolvent X)) : (stripGenerator X).graph =
    LinearMap.range ((logResolvent X).toLinearMap.prod (LinearMap.id - (logResolvent X).toLinearMap))
theorem generatorPower_graph (h : Function.Injective (logResolvent X)) (s : ℕ) : (generatorPower X s).graph =
    LinearMap.range ((logResolvent X ^ s).toLinearMap.prod LinearMap.id)
theorem mem_graph_generatorPower_one (h : Function.Injective (logResolvent X)) : (x, y) ∈ (generatorPower X 1).graph ↔
    ∃ hx : x ∈ (stripGenerator X).domain, y = x + stripGenerator X ⟨x, hx⟩
```

The first, the third and the case s = 1 of the second are proved in `lean/scratch/StripReviewJunk.lean` (`graph_strip`,
`power_one`), without `sorry` and with the standard axioms. For general s the same proof works, since powers of an
injective map are injective. The definitions do not change.

## C

### C1. The `else 0` branch of `stripUnitary` is never taken

`lean/CftAnyons/Defs/StripUnitary.lean:23` and the database note name 0 as the junk value when no solution exists. A
solution exists for every X and t. For normal X, ‖g_t(X)v‖ = ‖Xv‖, so Xv ↦ g_t(X)v extends to the closure of the range
and by 0 to its complement. For nonnormal X the right side is 0 and U = 0 solves the equation. This is proved as
`always_exists` in the same scratch file. So `stripUnitary_eq_zero_of_not_exists` (line 44) is vacuous. The only junk
value is an unspecified solution when the range of X is not dense, for example at X = 0, where `stripUnitary 0 t` may be
any operator. The docstring already says that nonunique choices are unspecified. Repair: say that the branch is never
taken and delete the vacuous lemma.

### C2. Values outside the regime that are not the fallback

`LogResolvent.lean:20` describes the `cfc` fallback correctly, and more precisely than "e or −e in the spectrum". At an
isolated spectral point e the function is continuous on the spectrum, so the calculus applies and gives 0 there. For
X = e on ℂ this gives L = 0 without any fallback. Two consequences are not named. An eigenvalue ±e that is isolated in
the spectrum makes L noninjective even when X is injective, so `stripGenerator` is the zero map. A self-adjoint X with
negative spectrum gets −log|X|: X = −1/2 and X = 1/2 on ℂ have the same `logResolvent`. Both examples are checked in the
scratch file. Repair: one sentence in the docstring of `stripGenerator`.

### C3. Three open interfaces use the old form of `StripSystem`

strip-words, strip-commutators and strip-combinations write `StripSystem l H 𝓗 R`, `labels` and `X i 0`. The structure
takes `κ` before `R`, and the stage operators are `M.T i 0`. Repair: correct the types before these modules are
dispatched. The three accepted interfaces are right.

## What was checked

**Definitions.**

- `stripGenerator`. Under the spectral theorem, ran L is the set of u with (1 − log x)u square integrable, which is the
  domain of log X, and v − Lv = −log X (Lv). Injectivity of X excludes an atom at 0. The condition inside
  `Submodule.toLinearPMap` holds if and only if L is injective (`cond_iff`). Otherwise the result is the zero map on
  ran L (`strip_junk`), as the docstring says. If L = 0 the domain is ⊥.
- `generatorPower`, `powerDomain`, `smoothDomain`. The graph is {(L^s v, v)}, the domain is ran L^s for every X, and the
  junk values are named correctly, including the case s = 0.
- `stripUnitary`. The sign is right: U_t = X^{−it} = e^{itA}. The function g_t is continuous on ℂ (proved), so normality
  is the only side condition of the complex calculus. For nonnormal X a solution of U ∘L X = 0 is chosen, as stated.
- The real power in (N). `T i 0 ^ h` is the calculus of x ↦ x^h on ℝ≥0. It needs 0 ≤ T and, when 0 is in the spectrum,
  h ≥ 0. The field has `T_nonneg` and h > 0, so the claim in the docstring holds.

**`StripSystem` against E1.**

- (M) is `tendsto_T`, for every label along an arbitrary filter, with Λ_i = J_i*.
- (N) has the order ∀ ε, ∃ h₀, ∀ h < h₀, eventually in i. For a nontrivial filter this is equivalent to
  lim_{h↓0} lim inf_i = ‖ξ‖², since the form is at most ‖ξ‖². The eventual set may depend on h, as in the source and in
  step ⟨1⟩3 of strip-limits. The operator is the one with label 0.
- (C_R) holds for all i and p, with constants that do not depend on i, and for 0 ≤ r ≤ R. The commutator is
  ad_P(B) = PB − BP with P on the left, as in the source. The norm is that of H i on both sides. `gen_spec` determines
  `gen` (`gen_unique`), and such a `gen` exists exactly when the smooth domain lies in the domain of the generator and is
  invariant.
- The source takes R ≥ 1, possibly ∞. Here R is any natural number, as the database says. For R = ∞ one uses the
  structures for all R with the same data.
- No field is vacuous for a nontrivial filter, and none states a conclusion of strip-limits. Injectivity and bounds of
  the X_p are not assumed. `c_nonneg` is not in the source and loses nothing.
- The label 0 is the constant lapse of E1. If the labels are ever a space of lapse functions, its `Zero` is the wrong
  element. No present module does this.

**The example.** It is an honest instance for every R, along `atTop` on ℕ, with generator log 2 and c = 1. It has only
the label 0, and all its commutators vanish. The hypotheses also hold without commutation. Take constant stages of finite
dimension, finitely many positive matrices A_p and T_p = e^{−A_p}. Since P ≥ 1, c_{r,p} = ‖ad_P^r(A_p)‖ works. This last
case is an argument by hand, not a Lean test.

**Interfaces.** All nine outputs of strip-generator-calculus, strip-transfer and strip-limits were copied into
`lean/scratch/StripReviewIface.lean`, with `(same X)` and `(same)` written out. They elaborate without a change of name
or type. The proofs there are `sorry`, so this checks only the statements.

**Instances.** In `norm_comm_le` the bracket elaborates through `LinearMap.instLieRingModule` over
`LieRing.ofAssociativeRing`, not through the bracket of the ring itself. It equals PB − BP, `Ring.instBracket` and the
`LieRing` bracket by `rfl`, the last two also at instance transparency. `Ring.lie_def`, `leibniz_lie`, `lie_skew` and
`lie_self` rewrite it (`lean/scratch/StripReviewBracket.lean`). No repair is needed. All data sits in a structure in
`Type`, and `gen_spec` is a proposition that only describes `gen`.

The scratch files are ignored by git. They were run with `lean/scripts/lake.sh env lean` from the worktree of the branch,
and no tracked file changed.
