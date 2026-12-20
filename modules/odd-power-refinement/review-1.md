# Review 1 of odd-power-refinement
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol (high). 2026-12-20.
Verdict: ACCEPT

The five outputs are true, they are the source's PR95.1 ⟨1⟩1 at odd p with the same constant, and the
proof needs no new idea. One interface fix is needed before `db.py accept`: as typed, the powered
hypotheses do not elaborate in Lean (finding 1).

## Findings

1. **minor**, interface types of `step`, `first_power` (binder `h`) and `gap_chain`, `heat_chain`,
   `heat_bound` (binder `hstep`). `∘L` is `infixr:80` and `^` is `infixr:75`, so
   `W† ∘L (1 + B) ^ p ∘L W` parses as `(W† ∘L (1 + B)) ^ (p ∘L W)` and fails to elaborate. I checked this
   with the v4.36.0 toolchain against the local Mathlib: "failed to synthesize HPow (H →L[ℂ] H) (K →L[ℂ] ?m) …".
   The chain binders `(U k)† ∘L (1 + (…)) ^ p ∘L U k` fail in the same way. The TeX statements are right.
   **Repair:** parenthesise the power, as in `W† ∘L ((1 + B) ^ p) ∘L W ≤ (1 + ε) • (1 + D) ^ p` and
   `(U k)† ∘L ((1 + ((D k).rTensor (F k) + c k • (N k).lTensor (K k))) ^ p) ∘L U k ≤ (1 + ε k) • (1 + D (k + 1)) ^ p`.
   The right-hand sides parse correctly, because `•` is `infixr:73`. The repair touches the interface, so
   the orchestrator makes it before acceptance locks the hash.
2. **nit**, ⟨1⟩8. Setting `ε̃_k = ε_k` and `U'_k = U_k` for `k ≥ L` is harmless but not needed. The chain
   inputs read the families only at `k < L`, so `ε̃_k = (1+ε_k)^{1/p} − 1` can be used for every `k`, which is
   simpler in Lean. The `U'` family still needs a default off `k < L`. Choosing it from
   `∀ k, ∃ W', k < L → …` handles that.
3. **nit**, ⟨1⟩6 and the source fit. The realigned `W'` is only a device for the spectral consequences. It
   does not keep the analysis structure of `U` (image containing `K_m ⊗ 0_n`, synthesis preserving
   punctures). That is why (4) and the §2 propagation cannot go through `first_power`. The notes already say
   this for (4). It is worth keeping in mind for any later module that wants the actual `U_n` at odd p.

No blocker and no major.

## Checked

**Question 1 (truth as typed).**
- *Lean.* With the parentheses of finding 1, all five interface types elaborate verbatim, and I proved
  all five in scratch Lean from the verified inputs: `scratch/review-odd-power-refinement/Proof.lean`, run
  with the toolchain binary and `LEAN_PATH`, not lake. There is no `sorry`, and `#print axioms` gives only
  `propext`, `Classical.choice` and `Quot.sound`. The compile shows no unused-variable warnings, so every
  hypothesis of every output is used.
- *The chain types.* A token comparison with the source text of `refinement_gap_chain`,
  `refinement_heat_chain` and `refinement_heat_bound` shows they are identical up to the declared changes:
  `(p : ℕ) (hp : Odd p)` after `(c ε : ℕ → ℝ)`, `^ p` on both sides of `hstep`, and `r ^ p *` in `hr`.
- *The real power.* `(1 + ε) ^ ((p : ℝ)⁻¹)` elaborates as `Real.rpow` at a base `≥ 1`, so it is the positive
  real p-th root. `Real.rpow_inv_natCast_pow` gives `κ^p = 1 + ε`. At `p = 1` it is `1 + ε`, at `ε = 0` it is `1`.
- *`hr`.* The source's r is a positive lower bound for `∏ a_n` with `a_n = (1+ε_n)^{−1/p}`. For `r > 0` that
  is `r^p ∏(1+ε_n) ≤ 1`, which is `hr`. On a single chain the two agree. Formula (2) has
  `r^p = exp(−L n_*^{−δ}/(1−β^δ))`, as the notes say.
- *Degenerate cases.* `r > 1` is impossible because `ε_k ≥ 0` forces `r^p ≤ 1`, so the margin hypothesis is
  never vacuously helped. At `L = 0`, `hr` says `r ≤ 1`, and the heat chain at `k = 0` is
  `Tr e^{−sD_0} ≤ e^s dim K_0` from `D_0 ≥ 0`. At `dim K = 0`, `step` is vacuous and `first_power` takes
  `W' = 0`. A non-surjective `W` is fine: `dim K ≤ dim H` comes from injectivity.
- *Numerics.* 3000 random instances with `p ∈ {1,3,5,11}`, `dim K ≤ dim H ≤ dim K + 3`, `1 + B` and `1 + D`
  indefinite and `W` non-surjective. I built the hypothesis to hold, with `D` from the real odd root where
  necessary. There were no violations, and the maximal slack was `−1e−12`, so the constant is attained and
  cannot be improved (`scratch/review-odd-power-refinement/num.py`).

**Question 2 (the source).** `step` is the source's ⟨1⟩1: `1+λ_j(D) ≥ a(1+λ_j(B))` with
`a = (1+ε)^{−1/p}`, rearranged, over `j < dim K`, and with the same min–max and odd-monotonicity route. The
upstream review's bullet on ⟨1⟩1 says the same. The detour through `first_power` loses nothing for the gap
and the heat bound. The verified first-power chain modules use `U_k` only through `hU` and `hstep`, and the
first-power inequality with constant `κ_k = a_k^{−1}` gives exactly the source's eigenvalue inequalities. The
product `r ∏(1+ε̃_k) ≤ 1` is the source's `r ≤ ∏ a_k`. The constants in the conclusions are unchanged.

**Question 3 (steps that need an idea).** None needs one.
- ⟨1⟩7 is `TensorProduct.adjoint_mapL` with `rTensor_eq_mapL` and `lTensor_eq_mapL`. It is the same five
  lines as in `RefinementHeatStep.lean:151–155`.
- ⟨1⟩8 is a dependent choice.
- ⟨1⟩9 uses `r > 0`, through `(r^p)^{1/p} = r` and `0 ≤ r^p`, and `1 + ε_k > 0`.
- ⟨1⟩1–⟨1⟩6 are correct as written.

**Question 4 (inputs).**
- Every declared input is used:
  - `compression` on `S = (1+B)^p` with `hS` and `hW`, at `j < dim K`.
  - `monotone` on `P ≤ R`, both self-adjoint on `K`, at `j < dim K`.
  - `affine` with `a = 1+ε ≥ 0` and `b = 0`. The Lean form has `b • 1`, which `zero_smul, add_zero` removes.
  - `power` for `B` at `j < dim H`, which is where ⟨1⟩1 is needed, and for `D` at `j < dim K`.
  - `realign` with `c = κ` and `hKH`.
  - `gap`, `heat` and `bound`, with every hypothesis passed through. For the heat outputs, `N_k`
    self-adjoint comes from `0 ≤ N_k`.
- Nothing undeclared is used except Mathlib facts: real powers, the tensor adjoint, and the injectivity rank
  bound. These are general facts and enter in Lean as Mathlib.
- No output hypothesis is unused.

## For the Lean prover

- **The real-power lemmas.** `Real.rpow_inv_natCast_pow (hx : 0 ≤ x) (hn : n ≠ 0) : (x ^ (n⁻¹ : ℝ)) ^ n = x`
  and `Real.pow_rpow_inv_natCast`, both in `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean`.
  - `Real.one_le_rpow` gives `ε̃ ≥ 0`.
  - Use `Real.mul_rpow` and `Real.rpow_le_one`.
  - The product lemma is **`Real.finsetProd_rpow`**, in `Pow/NNReal.lean`. There is no
    `Real.finset_prod_rpow` in this Mathlib.
- **Odd powers.** `Odd.pow_le_pow : a ^ n ≤ b ^ n ↔ a ≤ b` is more direct than `Odd.strictMono_pow`. Get
  `p ≠ 0` from `Odd p` by `rintro rfl; simp at hp`.
- **Self-adjointness.**
  - `((IsSelfAdjoint.one _).add hB).pow p` for the powers.
  - `hS.adjoint_conj W` for the compression.
  - `ContinuousLinearMap.isSelfAdjoint_real_smul` (in `ForMathlib/LoewnerForm.lean`) for `(1+ε) • T`.
  - `(hN k hk).isSelfAdjoint` from `0 ≤ N k`.
- **Dimension bound.** `LinearMap.finrank_le_finrank_of_injective`, with injectivity from
  `Function.LeftInverse.injective (g := W†) (DFunLike.congr_fun hW)`.
- **Route.** Prove `first_power` directly from `step` and `exists_isometry_compression_le_of_bottomEnergy_le`.
  Then prove one private lemma that builds the family `(U', ε̃)` with the four properties and the product
  bound, and derive each chain output from it in a single `exact` of the verified first-power lemma. The
  whole module is about 90 lines in scratch.
