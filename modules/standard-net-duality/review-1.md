# Review 1 of standard-net-duality
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, `notes` of the interface: `D(t)V(2πt)` uses letters that neither the interface nor the proof introduces. Write "the modular unitary of K(0,∞) at time t times U of the dilation with
   parameter 2πt". Nothing in the statement or the proof is affected.

No blocker, no major, no minor.

For the Lean prover, not findings:
- The identities of <1>2 are in `Defs/MobiusAction.lean`: `mobiusTranslate_add`, `mobiusDilate_add`, `mobiusRot_add`, `mobiusRot_two_pi`, `mobiusRot_periodic`, `mobiusDilate_mul_translate_mul_neg`.
  The last equality of <1>9 is `mobius_smul_compl`. <1>1 is `mem_symplComp_iff` with `adjoint_inner_right`.
- At review time `positive-translations`, `standard-subspace-modular` and `invariant-standard-subspace` are open and `one-particle-borchers` is a draft. This verdict takes their outputs as stated.

## Checked
**Lean run of the argument.** I wrote the proof of `main` in a scratch file outside the repository, following <1>1 to <1>9. The input types were explicit hypotheses, with an arbitrary function in the place of `modularUnitary` and
my transcription of the database definition in the place of `HasUpperExtension`, since neither declaration exists yet. The output type is the one of the interface, word for word. It elaborates, and the proof
closes with only `propext`, `Classical.choice` and `Quot.sound`. <2>1 of <1>5 was proved in a second file and enters the first as a hypothesis in the same form. So the inputs give the output exactly as typed, no hypothesis is
missing, and only the listed properties of the modular unitaries are used. The run does not say that the inputs are true.

**Statement.** Words and type agree: `≤` on arcs is inclusion, `compl` the interior of the complement, `symplComp` the set of x with Im⟨y,x⟩ = 0 for y in K, and `StandardSubspace` is closed, separating and cyclic. The
covariance hypothesis is an inclusion in both. Positive energy is the database condition on negative characters. Against Longo, Theorem 3.3.1 (`refs/longo/LN-Part1.pdf`): it is the third bullet, Haag duality. The first bullet
(modular unitaries are dilations) and the second (the reflection) are not claimed in the statement, the notes or the prose, and the remark says so for the first. Longo gets triviality of z from its independence of the arc. The proof
here does not need that.

**Degenerate cases.** H = 0 is trivial. For U trivial, covariance and transitivity make K(I) = K constant, and locality says K ⊆ K′. Then the inner product is real on K, so K + iK is closed, hence all of H, and K′ = K. So the claim
holds there without the theorem.

**Signs.** Re-derived by hand on points of the line.
- δ_s τ_a δ_s⁻¹ : x ↦ x + e^s a. δ_s w and w δ_{-s} are both x ↦ -e^s/x. So δ_s τ'_a δ_s⁻¹ = τ'_{e^{-s}a}.
- <1>4 has e^{-2πt}. In <1>5 Borchers at time r for K′ gives D_{-r} on the left and e^{-2πr}, so r = -t gives e^{2πt}. The modular unitary (Y/X)^{it} is Δ^{it}, which agrees with Longo, Theorem 2.2.1.
- In Z_t the two scalings cancel for both families: e^{-2πt}e^{2πt} for τ, e^{2πt}e^{-2πt} for τ'.

**Borchers for K′.** τ'_{-a} is x ↦ x/(1+ax), so for a ≥ 0 it is U(τ'_{-a}) that maps K into K, and its adjoint U(τ'_a) maps K′ into K′. The family a ↦ U(τ'_a) is the conjugate of a ↦ U(τ_a) with the same sign of a, so it
is the one with the extension to the upper half-plane. T(-a) = T(a)* holds for both families because U is unitary and τ, τ' are inverse at -a. All hypotheses of `one-particle-borchers.main` are met with one and the same family.

**<1>6.** The g for which U(g) commutes with Z_t form a subgroup. It contains τ_a and w τ_a w⁻¹ for all real a, which is the hypothesis of `generate` since R(-π) = w⁻¹. No continuity in t and no group law of Z_t is used.

**Inclusions and equalities.** Isotony is used only for τ_a I₀ ⊆ I₀ and τ'_{-a} I₀ ⊆ I₀. Everywhere else covariance is used as an inclusion, with an equality of arcs: w I₀ = I₀′, w⁻¹I₀′ = I₀, δ I₀ = I₀, g I₀ = I. That
U(δ) and D_t map K into K is enough in <1>7, equality is not needed.

**<1>7 and <1>8.** δwδ = w, and D_tU(w) = Z_tU(wδ) = U(w)U(δ)Z_t = U(w)Z_tU(δ), as stated. In <1>8 the smaller space is K(I₀′), the larger one is K′, and the invariance is under the modular unitaries of K′, which are D_{-t}. <1>7 holds
for all real t, so this is exactly the hypothesis of `invariant-standard-subspace.main`. Both spaces are standard, K(I₀′) by hypothesis and K′ by the definition.

**<1>9.** U(g) maps K into K(I), so its adjoint maps K(I)′ into K′ = K(I₀′), and U(g) maps this into K(gI₀′) = K(I′). The direction of <1>1 is right, and no equality U(g)K = K(I) is needed.

**Interface.** The types of the fourteen module inputs are the types that the source modules declare as outputs. Every cited definition is declared. No literature truth is used, and there is no cycle. The prose follows the same
argument and claims nothing more.
