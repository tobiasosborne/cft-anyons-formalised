/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.Results.Nets.AlphabetChart
import CftAnyons.Results.Nets.FiniteCircuitApproximation
import CftAnyons.Results.Nets.UniformSubspaceCutoff

/-! # Finite alphabets of a cyclic vector code

Finite alphabets of the stages of a cyclic vector code with circuits between them that approximate
the circuits of the code. What else the alphabets have to catch enters as a condition that holds for
all large finite alphabets, so that one alphabet serves the vacuum and finitely many sectors. -/

@[expose] public section

open scoped InnerProduct Topology
open ContinuousLinearMap Filter

namespace CftAnyons

private theorem exists_alphabet_exhaustion (β : Type) [Countable β] :
    ∃ G : ℕ → Finset β, Monotone G ∧ ∀ x, ∃ j, x ∈ G j := by
  obtain ⟨f, hf⟩ := exists_injective_nat β
  refine ⟨fun j ↦ (Finset.range j).preimage f hf.injOn, ?_, ?_⟩
  · intro i j hij
    exact Finset.monotone_preimage hf (Finset.range_mono hij)
  · intro x
    exact ⟨f x + 1, Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _))⟩

private theorem exists_chart {n : ℕ} [NeZero n] {β E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis (ZMod n → β) ℂ E) (G : Finset β) :
    ∃ (σ : Fin G.card ↪ β) (e : SpinWords n G.card →L[ℂ] E), Set.range σ = G ∧ e† ∘L e = 1 ∧
      e ∘L e† = alphabetProjection b (Set.range σ) ∧
      ∀ v, e (spinWordBasis n G.card v) = b (σ ∘ v) := by
  let σ : Fin G.card ↪ β := G.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hσ : Set.range σ = G := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact (G.equivFin.symm v).property
    · intro hx
      exact ⟨G.equivFin ⟨x, hx⟩, congrArg Subtype.val (G.equivFin.symm_apply_apply ⟨x, hx⟩)⟩
  obtain ⟨e, he, heQ, hev⟩ := alphabet_chart b σ
  exact ⟨σ, e, hσ, he, heQ, hev⟩

/-- All large finite alphabets catch a finite-dimensional band `P` of an encoding `M` in the word
space up to `ε`. Auxiliary to `module: finite-spin-tower-exists.exists`. -/
theorem eventually_alphabet_cutoff {n : ℕ} [NeZero n] {β E K : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (b : HilbertBasis (ZMod n → β) ℂ E) (M : K →L[ℂ] E) (P : K →L[ℂ] K)
    [FiniteDimensional ℂ (LinearMap.range P.toLinearMap)] {ε : ℝ} (hε : 0 < ε)
    {G : ℕ → Finset β} (hG : Monotone G) (hcover : ∀ x, ∃ j, x ∈ G j) :
    ∀ᶠ j in atTop, ‖(1 - alphabetProjection b (G j)) ∘L M ∘L P‖ ≤ ε := by
  let Q (j : ℕ) := alphabetProjection b (G j)
  have hQ : ∀ ψ, Tendsto (fun j ↦ Q j ψ) atTop (𝓝 ψ) :=
    tendsto_alphabetProjection b (fun _ _ hij ↦ hG hij) (Set.iUnion_eq_univ_iff.mpr hcover)
  have : FiniteDimensional ℂ (LinearMap.range (M ∘L P).toLinearMap) := by
    change FiniteDimensional ℂ (LinearMap.range (M.toLinearMap ∘ₗ P.toLinearMap))
    rw [LinearMap.range_comp]
    infer_instance
  obtain ⟨m, hm⟩ := exists_norm_one_sub_comp_le Q hQ (M ∘L P) _ hε
  filter_upwards [eventually_ge_atTop m] with j hj
  have hproj (i : ℕ) : IsStarProjection (Q i) := isStarProjection_alphabetProjection b (G i)
  have hsmall : Q m ∘L Q j = Q m := alphabetProjection_comp_of_subset b (hG hj)
  have hlarge : Q j ∘L Q m = Q m := by
    have h := congrArg adjoint hsmall
    rw [adjoint_comp, ← star_eq_adjoint, ← star_eq_adjoint,
      (hproj j).isSelfAdjoint.star_eq, (hproj m).isSelfAdjoint.star_eq] at h
    exact h
  have heq : (1 - Q j) ∘L (1 - Q m) = 1 - Q j := by
    simp only [comp_sub, sub_comp, hlarge, one_def, comp_id, id_comp,
      sub_self, sub_zero]
  change ‖(1 - Q j) ∘L (M ∘L P)‖ ≤ _
  rw [← heq, comp_assoc]
  exact (opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right (hproj j).one_sub.norm_le (norm_nonneg _)).trans
      (by simpa only [one_mul] using hm))

/-- An alphabet that catches a unit vector of an encoding up to an error below one is not empty.
Auxiliary to `module: finite-spin-tower-exists.exists`. -/
theorem alphabet_card_pos {n : ℕ} [NeZero n] {β E K : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (b : HilbertBasis (ZMod n → β) ℂ E) {M : K →L[ℂ] E} (hM : M† ∘L M = 1)
    {P : K →L[ℂ] K} {Ω : K} (hP : P Ω = Ω) (hΩ : ‖Ω‖ = 1) {d : ℕ} (σ : Fin d → β) {ε : ℝ}
    (hε : ε < 1) (hcut : ‖(1 - alphabetProjection b (Set.range σ)) ∘L M ∘L P‖ ≤ ε) : 0 < d := by
  classical
  by_contra! h
  obtain rfl := Nat.eq_zero_of_le_zero h
  have hQ : alphabetProjection b (Set.range σ) = 0 := by
    apply wordBasis_ext (b := b)
    intro w
    rw [alphabetProjection_apply_basis, ite_eq_right, zero_apply]
    intro hw
    obtain ⟨i, -⟩ := hw 0
    exact i.elim0
  have hb := ((1 - alphabetProjection b (Set.range σ)) ∘L M ∘L P).le_opNorm Ω
  rw [hQ, sub_zero, comp_apply, one_apply_eq_self, comp_apply, hP,
    M.norm_map_iff_adjoint_comp_self.mpr hM, hΩ, mul_one] at hb
  rw [hQ, sub_zero] at hcut
  exact hε.not_ge (hb.trans hcut)

/-- Finite alphabets of all stages of a cyclic vector code, with their charts `e` and with circuits
`L` between them that approximate the circuits of the code up to `ε`. The alphabets satisfy any
condition `good` that holds for all large members of every exhaustion by finite sets.
Auxiliary to `module: finite-spin-tower-exists.exists`. -/
theorem exists_alphabet_refinements {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (C : CyclicVectorCode A R)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (good : ∀ k, Set (C.β k) → Prop)
    (hgood : ∀ k (G : ℕ → Finset (C.β k)), Monotone G → (∀ x, ∃ j, x ∈ G j) →
      ∀ᶠ j in atTop, good k (G j)) :
    ∃ (d : ℕ → ℕ) (σ : ∀ k, Fin (d k) ↪ C.β k) (e : ∀ k, SpinWords (C.n k) (d k) →L[ℂ] C.𝒟 k)
      (L : ∀ k, BinCircuit (C.n k) (C.n (k + 1)) (C.n_succ k) (spinWordBasis (C.n k) (d k))
        (spinWordBasis (C.n (k + 1)) (d (k + 1))) C.depth C.width),
      (∀ k, good k (Set.range (σ k))) ∧ (∀ k, (e k)† ∘L e k = 1) ∧
      (∀ k, e k ∘L (e k)† = alphabetProjection (C.basis k) (Set.range (σ k))) ∧
      (∀ k v, e k (spinWordBasis (C.n k) (d k) v) = C.basis k (σ k ∘ v)) ∧
      ∀ k, ‖e (k + 1) ∘L (L k).op - (C.circuit k).op ∘L e k‖ ≤ ε k := by
  have := C.countable
  choose G hG hcover using fun k ↦ exists_alphabet_exhaustion (C.β k)
  choose σ e hσ he heQ hev using fun k j ↦ exists_chart (C.basis k) (G k j)
  have hcut k : ∀ᶠ j in atTop, good k (Set.range (σ k j)) := by
    simpa only [hσ] using hgood k (G k) (hG k) (hcover k)
  have hnext (k i : ℕ) : ∀ᶠ j in atTop,
      ∃ L : BinCircuit (C.n k) (C.n (k + 1)) (C.n_succ k)
        (spinWordBasis (C.n k) (G k i).card) (spinWordBasis (C.n (k + 1)) (G (k + 1) j).card)
        C.depth C.width, ‖e (k + 1) j ∘L L.op - (C.circuit k).op ∘L e k i‖ ≤ ε k :=
    exists_spin_circuit_approx (C.circuit k) (σ k i) (e k i) (hev k i) (he k i) (G (k + 1))
      (hG (k + 1)) (hcover (k + 1)) _ (σ (k + 1)) (hσ (k + 1)) (e (k + 1)) (hev (k + 1))
      (he (k + 1)) _ (hε k)
  choose next hnext using fun k i ↦ ((hcut (k + 1)).and (hnext k i)).exists
  obtain ⟨j₀, hj₀⟩ := (hcut 0).exists
  let j : ℕ → ℕ := Nat.rec j₀ next
  have hj : ∀ k, good k (Set.range (σ k (j k)))
    | 0 => hj₀
    | k + 1 => (hnext k (j k)).1
  choose L hL using fun k ↦ (hnext k (j k)).2
  exact ⟨fun k ↦ (G k (j k)).card, fun k ↦ σ k (j k), fun k ↦ e k (j k), L, hj,
    fun k ↦ he k (j k), fun k ↦ heQ k (j k), fun k ↦ hev k (j k), hL⟩

end CftAnyons
