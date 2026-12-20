# Review 1 of output-words
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-20.
Verdict: ACCEPT

Both outputs are true as stated, for every filter, every parameter type, zero spaces and every real `T`. Every step is
correct, and no step needs an idea that the proof does not give. The two minors concern the interface, not the proof.

## Findings

1. **minor**, step <1>12 and the interface: the strong continuity of $t\mapsto U^X_t\xi$ is proved here but is not an output,
   and later modules need it. `thermal-probe-criterion` uses "continuity of the limit at t = 0" for (5) ⇒ (2). None of its
   declared inputs gives it: `translate` gives only total boundedness of the orbits, which does not imply continuity.
   `smeared-probe` and `smeared-products` need it too, at least for the measurability of the integrand
   $t\mapsto g(t)B_t\xi$. A search of the interfaces and of `lean/` found no other statement of it.
   Repair: add an output `continuity`, for instance
   `(X) (h0 : 0 ≤ X) (h1 : X ≤ 1) (hinj : Function.Injective X) (ξ) : Continuous fun t : ℝ ↦ stripUnitary X t ξ`.
   Its proof is <1>8–<1>12 unchanged, which use only that $X$ is injective with $0\le X\le 1$. Then list it as an input of the
   three modules named. Alternatively put it in a small module of its own.

2. **minor**, interface, steps <1>2 and <1>3: the two outputs do not give the closure of full output under adjoints, change of
   parameters, sums and scalar multiples. `thermal-probe-criterion` applies `heat-trace.scalar`, whose hypothesis is
   `FullOutput W w`, to $W=(B_t-B)^\dagger(B_t-B)$. `smeared-products` needs finite linear combinations of products. All of this
   follows from the definition in a few lines, but two modules would prove it separately.
   Repair: add one output, or public lemmas next to the definition, with: `FullOutput (B†) (b†)` (swap the fields, use
   $B^{\dagger\dagger}=B$); `FullOutput (B ∘ f) (b ∘ f)` for `f : Λ₁ → Θ` (this is <1>3); `FullOutput (B - C) (b - c)` and
   `FullOutput (a • B) (a • b)` over one `Θ`. For the difference, the set $\{b(\theta)\xi-c(\theta)\xi\}$ is inside the
   difference of two totally bounded sets. Without this, the criterion can still expand the square into four products and use
   linearity of the trace, so nothing is blocked.

3. **nit**, step <1>9: the elementary proof that the spectrum lies in the unit disc is correct, but the library already has the
   stronger fact that it lies over $[0,1]$ (see below). The Lean proof should not follow this step.

4. **nit**, steps <1>9 and <1>11: "As $X\ge0$" and "$X$ is self-adjoint" rest on the definition of the Loewner order, which is
   not cited. It comes with `heat-limit`, so no input is missing.

## Checked

**Statement `product`, field by field.**
- Bound: a bound `M < 0` forces an empty parameter type, since `‖b θ‖ ≤ M` is required even when the index type is empty.
  `max M 0` then serves, and $MN$ with $M,N\ge0$ is a bound.
- Total boundedness of $\{b(\theta)c(\theta')\xi\}$ needs three things: that $\{c(\theta')\xi\}$ is totally bounded, that
  $\{b(\theta)\eta\}$ is totally bounded at each of finitely many net points $\eta$, and the uniform bound on $\|b(\theta)\|$.
  All three are fields of the hypotheses. The adjoint set uses the adjoint fields in the order $c^\dagger b^\dagger$.
- Convergence: the decomposition <1>6<2>3 uses only $j_i^\dagger j_i=1$. It does not use $j_ij_i^\dagger=1$, $JJ^\dagger=1$ or any
  relation between the ranges. I checked the identity by hand, and numerically with random isometries of unrelated ranges
  (error $10^{-14}$).
- Empty `Θ` or `Θ'`, `l = ⊥`, an empty index type and zero spaces: all fields hold, and no step chooses a parameter.

**Statement `translate`.** For `T < 0` the type `Set.Icc (-T) T` is empty. For `T = 0` the claim is the hypothesis, as $U_0=1$.
For `l = ⊥` the total boundedness is still a real claim about the limit, and <1>12 and <1>14<2>2 prove it without the filter.
A numerical heat limit with a probe that acts on an escaping mode had translate and adjoint errors, uniform on $|t|\le3$, that
fell in proportion to the heat error.

**Steps.**
- <1>4, <1>5: the constants are right, also for $M=0$. The finite net is chosen before $i$, so one eventual set serves all
  $\lambda$ and all $\zeta\in S$.
- <1>6: one eventual set for $D$ at $\xi$ and one from <1>5 for $A$ on $S_\xi$, both independent of the parameters.
- <1>8: $G_t$ is exactly the symbol in `stripUnitary`, with the same sign and $\log\|z\|$. The Lipschitz constant 1 is right.
  The best constant is $\sup x|\log x|=1/e$, which sampling over the disc reproduced.
- <1>9, <1>10: the complex spectrum and the complex calculus are used throughout, as in `stripUnitary`. Additivity and the norm
  bound are used as the truth states them, with $c=|t-s|\ge0$.
- <1>11: matches the truth `dense`, with self-adjointness from $0\le X$.
- <1>12: the estimate is uniform in $s,t$, and $\eta$ is chosen before $\delta$. The norm bound 2 also holds on the zero space.
- <1>13: follows from the group law and unitarity in `basic` alone.
- <1>14: `HeatLimit.tendsto_stripUnitary` has exactly the form of (iii), with one eventual set for all `t ∈ Set.Icc (-T) T`, any
  filter and any real `T`. The adjoints follow by $t\mapsto-t$, which preserves $[-T,T]$.
- <1>15: $(\theta,t)\mapsto((t,\theta),-t)$ is well defined and gives `timeTranslate`. A change of parameters keeps all five
  fields: the sets of vectors become subsets, and the other fields specialise.

**Source** (`thermal-probes.md` §2, third paragraph, and `physical-time.md` §2, both at 7ca309f). The module says what the source
needs: uniformity on bounded time sets, the adjoints, and fixed words with independent times in compact sets, by `translate` for
each letter and then repeated `product`. The identity as a probe is `heat-functions.identity`. Maps between two labels are left
to `thermal-sectors`, as the interface says.

**Inputs.** All eight declared inputs are used, each as its interface states it. No undeclared result is used.

## For the Lean prover

Each name was found in Mathlib v4.36.0 or under `lean/`. Nothing was compiled against the library.

- <1>12 directly: `ContinuousLinearMap.tendsto_apply_of_bounded_of_denseRange` (`ForMathlib/ContinuousLinearMapBounds.lean`) with
  the filter `𝓝 s` on `ℝ`, `R = X` and `C = 2`. It needs only <1>10 and the bound 2. Continuity is enough, since <1>14 does not
  need uniform continuity.
- <1>11: `IsSelfAdjoint.denseRange_of_injective`, in the same file.
- <1>9: `spectrum_re_mem_unitInterval_of_nonneg_le_one` (`ForMathlib/CfcIsometryComp.lean`) with
  `IsSelfAdjoint.mem_spectrum_eq_re`. `HeatFunctions/Strip.lean` shows the pattern in `cfc_ext_stripSymbol_eq`.
- <1>8: `continuous_stripUnitary_symbol` (`Defs/StripUnitary.lean`), `Real.norm_exp_I_mul_ofReal_sub_one_le`,
  `Real.abs_log_mul_self_lt`. The estimate is already proved on `[0,1]` as `norm_stripSymbol_sub_apply_le` in
  `HeatFunctions/Strip.lean`, but that lemma is `private`, so its proof has to be copied.
- <1>10: `cfc_sub`, `norm_cfc_le`.
- <1>4, <1>5: `Metric.totallyBounded_iff`, `TotallyBounded.subset`, `Filter.eventually_all_finite`
  (alias `Set.Finite.eventually_all`). The centres need not lie in the set, as in the proof.
- <1>14: `IsCompact.totallyBounded`, `isCompact_Icc`, `ContinuousLinearMap.norm_map_of_mem_unitary` with
  `ContinuousLinearMap.opNorm_le_bound`. Avoid `CStarRing.norm_of_mem_unitary`, which needs a nontrivial algebra.
- <1>13: `Unitary.star_mul_self_of_mem`, `left_inv_eq_right_inv`, `ContinuousLinearMap.star_eq_adjoint`.
- <1>1, <1>7: `LinearIsometry.adjoint_comp_self`, `LinearIsometry.opNorm_toContinuousLinearMap_le_one`,
  `LinearIsometry.norm_adjoint_toContinuousLinearMap_apply_le`, `ContinuousLinearMap.adjoint_comp`.
- `HeatLimit.FullOutput.of_isEmpty` settles empty parameter types, if a case split is wanted for the sign of `M`.
- Name clash: inside the proof of `CftAnyons.HeatLimit.FullOutput.timeTranslate` the short name `timeTranslate` means the theorem
  itself. Write `CftAnyons.timeTranslate` there. A toy file with the same name pattern failed on `unfold` for this reason.
