/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChargeCancellation
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.Defs.HilbertTensor
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.ExpectationBasis
import CftAnyons.Results.Nets.SpatialSplit
import CftAnyons.Results.Nets.SplitArcAlgebras
import Mathlib.Algebra.Star.Unitary

/-!
# Finite two-interval index gives charge cancellation

Module `rigidity-from-finite-index`. Let `ρ` be transportable and localised in the bounded arc `I`,
and let `C` be a bounded arc to the right of `I`. A one-element basis for the expectation of the
two-interval inclusion of `I` and `C` gives the canonical endomorphism `γ` and an isometry `w` that
intertwines the identity with `γ`. The module decoupled-representation turns `γ` into a
transportable endomorphism `η` localised in `C`. A transporter `u` of `ρ` from `I` to `C` lies in
the dual algebra of the two arcs. In the picture of the spatial split the isometry `γ(u)* w`,
applied to `ξ ⊗ Ω`, puts the vacuum into `η ρ = ρ η`.

The proof uses no modular theory and no positivity of the energy, and of the vacuum only that it is
a unit vector. The endomorphism `ρ` may be reducible, with infinite multiplicity.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped CftAnyons

namespace CftAnyons.CircleNet

/-- Placeholder for `decoupled-representation.localised`. -/
private theorem HasFiniteTwoIntervalIndex.exists_localised
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A : CircleNet H} (hi : A.HasFiniteTwoIntervalIndex)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {m : H →L[ℂ] H} (W : H ≃ₗᵢ[ℂ] H ⊗̂ H)
    (hE : IsNormalExpectation (A.twoArcAlgebra (.ofIoo a b hab) (.ofIoo c d hcd))
      (A.twoArcDual (.ofIoo a b hab) (.ofIoo c d hcd)) E)
    (hm : IsExpectationBasis (A.twoArcDual (.ofIoo a b hab) (.ofIoo c d hcd)) E m)
    (hW : ∀ x ∈ A.algebras (.ofIoo a b hab), ∀ y ∈ A.algebras (.ofIoo c d hcd),
      W.conjStarAlgEquiv (x * y) = HilbertTensor.map x y)
    {L : ProperArc} (hL : L.IsBounded) :
    ∃ (η : (H →L[ℂ] H) → (H →L[ℂ] H)) (Z : H ≃ₗᵢ[ℂ] H ⊗̂ H),
      A.IsLocalisedIn η L ∧ A.IsTransportable η ∧
      (∀ x ∈ A.algebras (.ofIoo a b hab),
        Z.conjStarAlgEquiv (η x) = W.conjStarAlgEquiv (E (star m * x * m))) ∧
      ∀ K : ProperArc, K.IsBounded → Disjoint (K : Set (OnePoint ℝ)) (ProperArc.ofIoo a b hab) →
        ∀ y ∈ A.algebras K, Z.conjStarAlgEquiv (η y) = HilbertTensor.map y 1 := by
  sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H}

/-! ### Arcs of the real chart -/

/-- A bounded arc that misses the end points of an interval lies in it or is disjoint from it. -/
private theorem le_or_disjoint_ofIoo {K : ProperArc} (hK : K.IsBounded) {a b : ℝ} (hab : a < b)
    (ha : (a : OnePoint ℝ) ∉ K) (hb : (b : OnePoint ℝ) ∉ K) :
    K ≤ .ofIoo a b hab ∨ Disjoint (K : Set (OnePoint ℝ)) (ProperArc.ofIoo a b hab) := by
  obtain ⟨p, q, hpq, rfl⟩ := hK.eq_ofIoo
  rw [← SetLike.mem_coe, ProperArc.coe_ofIoo, OnePoint.coe_injective.mem_set_image, mem_Ioo,
    not_and_or, not_lt, not_lt] at ha hb
  change (ProperArc.ofIoo p q hpq : Set (OnePoint ℝ)) ⊆ ProperArc.ofIoo a b hab ∨ _
  simp only [ProperArc.coe_ofIoo, image_subset_image_iff OnePoint.coe_injective,
    disjoint_image_iff OnePoint.coe_injective]
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact .inr (disjoint_left.2 fun x hx hx' ↦ (hb.trans_lt hx.1).not_gt hx'.2)
    · exact .inl (Ioo_subset_Ioo ha hb)
  · exact .inr (disjoint_left.2 fun x hx hx' ↦ (hx.2.trans_le ha).not_gt hx'.1)

/-- Two intervals with a gap between them have disjoint closures. -/
private theorem disjoint_closure_ofIoo {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Disjoint (closure (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)))
      (closure (ProperArc.ofIoo c d hcd : Set (OnePoint ℝ))) := by
  have h {p q : ℝ} (hpq : p < q) : closure (ProperArc.ofIoo p q hpq : Set (OnePoint ℝ)) ⊆
      ((↑) : ℝ → OnePoint ℝ) '' Icc p q := by
    rw [ProperArc.coe_ofIoo]
    exact closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image OnePoint.continuous_coe).isClosed
  refine Disjoint.mono (h hab) (h hcd) ((disjoint_image_iff OnePoint.coe_injective).2 ?_)
  exact disjoint_left.2 fun x hx hx' ↦ (hx.2.trans_lt hbc).not_ge hx'.1

/-! ### Extension of an intertwining isometry -/

/-- An isometry that intertwines the identity with a normal representation of the algebra of an arc
on the smaller arcs that miss a finite set intertwines them on the whole arc. -/
private theorem intertwines_of_finite (hadd : A.IsStronglyAdditive) {J : ProperArc}
    {F : Set (OnePoint ℝ)} (hF : F.Finite) {σ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hσ : A.IsLocallyNormalRep {J} σ) {T : H →L[ℂ] H} (hT : star T * T = 1)
    (h : ∀ K : ProperArc, K ≤ J → Disjoint (K : Set (OnePoint ℝ)) F →
      ∀ a ∈ A.algebras K, σ a * T = T * a) :
    ∀ a ∈ A.algebras J, σ a * T = T * a := by
  have hTT (x : H →L[ℂ] H) : star T * (T * x) = x := by rw [← mul_assoc, hT, one_mul]
  -- the range projection `T T*` commutes with the representation, first off `F`
  have hP₀ (K : ProperArc) (hK : K ≤ J) (hd : Disjoint (K : Set (OnePoint ℝ)) F) (a : H →L[ℂ] H)
      (ha : a ∈ A.algebras K) : Commute (σ a) (T * star T) := by
    have h₁ := congr(star $(h K hK hd _ (star_mem ha)))
    rw [hσ.map_star J rfl a (A.algebras.monotone hK ha), star_mul, star_mul, star_star,
      star_star] at h₁
    rw [commute_iff_eq, ← mul_assoc, h K hK hd a ha, mul_assoc, mul_assoc, h₁]
  -- and then everywhere, because the reflection at the range conjugates `σ` to `σ`
  have hP (a : H →L[ℂ] H) (ha : a ∈ A.algebras J) : Commute (σ a) (T * star T) := by
    have hproj : IsStarProjection (T * star T) :=
      ⟨by rw [IsIdempotentElem, mul_assoc, hTT], .mul_star_self T⟩
    have hS := hproj.two_mul_sub_one_mem_unitary
    have hcomm {x : H →L[ℂ] H} : Commute x (T * star T) → Commute x (2 * (T * star T) - 1) :=
      fun hx ↦ ((Commute.ofNat_right x 2).mul_right hx).sub_right (.one_right x)
    have h₁ : (2 * (T * star T) - 1) * σ a * star (2 * (T * star T) - 1) = σ a :=
      hadd.eqOn_of_finite J hF (hσ.conj ⟨_, hS⟩) hσ (fun K hK hd b hb ↦ by
        change (2 * (T * star T) - 1) * σ b * star (2 * (T * star T) - 1) = σ b
        rw [← (hcomm (hP₀ K hK hd b hb)).eq, mul_assoc, Unitary.mul_star_self_of_mem hS,
          mul_one]) ha
    have h₂ : σ a * (2 * (T * star T) - 1) = (2 * (T * star T) - 1) * σ a := by
      conv_lhs => rw [← h₁]
      rw [mul_assoc, Unitary.star_mul_self_of_mem hS, mul_one]
    rw [mul_sub, sub_mul, mul_one, one_mul, sub_left_inj, two_mul, mul_add, add_mul, ← two_smul ℂ,
      ← two_smul ℂ (T * star T * σ a)] at h₂
    exact smul_right_injective _ two_ne_zero h₂
  have hPT (a : H →L[ℂ] H) (ha : a ∈ A.algebras J) : T * (star T * (σ a * T)) = σ a * T := by
    rw [← mul_assoc, ← mul_assoc, ← (hP a ha).eq, mul_assoc, mul_assoc T, hT, mul_one]
  -- so the compression of `σ` is a representation, and it is the identity off `F`
  have hτ : A.IsLocallyNormalRep {J} fun a ↦ star T * σ a * T := by
    refine ⟨by rw [hσ.map_one, mul_one, hT], ?_, ?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
    · intro a ha b hb
      rw [hσ.map_add _ rfl a ha b hb, mul_add, add_mul]
    · intro z a ha
      rw [hσ.map_smul _ rfl z a ha, mul_smul_comm, smul_mul_assoc]
    · intro a ha b hb
      simp only [mul_assoc]
      rw [hPT b hb, hσ.map_mul _ rfl a ha b hb, mul_assoc]
    · intro a ha
      simp only [hσ.map_star _ rfl a ha, star_mul, star_star, mul_assoc]
    · exact (hσ.normal _ rfl).mul (star T) T
  intro a ha
  have h₁ : star T * σ a * T = a := hadd.eqOn_of_finite J hF hτ (isLocallyNormalRep_id A _)
    (fun K hK hd b hb ↦ by
      change star T * σ b * T = b
      rw [mul_assoc, h K hK hd b hb, hTT]) ha
  rw [← hPT a ha, ← mul_assoc (star T), h₁]

/-! ### The isometry -/

/-- The isometry `T = Z* W g W* j` with `j ξ = ξ ⊗ Ω`, for an isometry `g`. An operator `x` whose
image under `Z` is intertwined by `W g W*` with `a ⊗ 1` is intertwined by `T` with `a`. -/
private theorem exists_isometry {Ω : H} (hΩ : ‖Ω‖ = 1) (Z W : H ≃ₗᵢ[ℂ] H ⊗̂ H) {g : H →L[ℂ] H}
    (hg : star g * g = 1) :
    ∃ T : H →L[ℂ] H, star T * T = 1 ∧ ∀ x a : H →L[ℂ] H,
      Z.conjStarAlgEquiv x * W.conjStarAlgEquiv g = W.conjStarAlgEquiv g * HilbertTensor.map a 1 →
        x * T = T * a := by
  have hg' : ∀ ξ, ‖g ξ‖ = ‖ξ‖ := (norm_map_iff_adjoint_comp_self g).2 hg
  let T : H →L[ℂ] H := (Z.symm.toContinuousLinearEquiv : H ⊗̂ H →L[ℂ] H) ∘L
    W.conjStarAlgEquiv g ∘L HilbertTensor.tmul.flip Ω
  have hT (ξ : H) : T ξ = Z.symm (W.conjStarAlgEquiv g (HilbertTensor.tmul ξ Ω)) := rfl
  refine ⟨T, (norm_map_iff_adjoint_comp_self T).1 fun ξ ↦ ?_, fun x a h ↦ ?_⟩
  · rw [hT, Z.symm.norm_map, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W.norm_map, hg',
      W.symm.norm_map, HilbertTensor.norm_tmul, hΩ, mul_one]
  · ext ξ
    have h₁ := congr($h (HilbertTensor.tmul ξ Ω))
    simp only [mul_apply_eq_comp, HilbertTensor.map_tmul, one_apply_eq_self] at h₁ ⊢
    rw [hT, hT, ← h₁, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply Z, Z.symm_apply_apply]

/-! ### The two composites -/

/-- Endomorphisms localised in disjoint bounded arcs commute on the bounded arcs. -/
private theorem comp_comm_of_disjoint (hadd : A.IsStronglyAdditive)
    {ρ η : (H →L[ℂ] H) → (H →L[ℂ] H)} {I C : ProperArc} (hρ : A.IsLocalisedIn ρ I)
    (hη : A.IsLocalisedIn η C) (hd : Disjoint (I : Set (OnePoint ℝ)) C) {J : ProperArc}
    (hJ : J.IsBounded) {a : H →L[ℂ] H} (ha : a ∈ A.algebras J) : ρ (η a) = η (ρ a) := by
  obtain ⟨L, hL, hIL, hCL⟩ := ProperArc.exists_bounded_superarc hρ.bounded hη.bounded
  obtain ⟨M, hM, hLM, hJM⟩ := ProperArc.exists_bounded_superarc hL hJ
  have hIM := hIL.trans hLM
  have hCM := hCL.trans hLM
  have hsub : {M} ⊆ {J : ProperArc | J.IsBounded} := singleton_subset_iff.2 hM
  obtain ⟨a₀, b₀, hab, rfl⟩ := hρ.bounded.eq_ofIoo
  obtain ⟨c₀, d₀, hcd, rfl⟩ := hη.bounded.eq_ofIoo
  refine hadd.eqOn_of_finite M (F := {(a₀ : OnePoint ℝ), (b₀ : OnePoint ℝ), (c₀ : OnePoint ℝ),
    (d₀ : OnePoint ℝ)}) (by simp) ((hρ.comp hη hIM hCM hM).rep.mono hsub)
    ((hη.comp hρ hCM hIM hM).rep.mono hsub) (fun K hKM hK b hb ↦ ?_) (A.algebras.monotone hJM ha)
  have hKb : K.IsBounded := fun h ↦ hM (closure_mono hKM h)
  have hF {x : ℝ} (hx : (x : OnePoint ℝ) ∈ ({(a₀ : OnePoint ℝ), (b₀ : OnePoint ℝ),
      (c₀ : OnePoint ℝ), (d₀ : OnePoint ℝ)} : Set (OnePoint ℝ))) : (x : OnePoint ℝ) ∉ K :=
    disjoint_right.1 hK hx
  change ρ (η b) = η (ρ b)
  rcases le_or_disjoint_ofIoo hKb hab (hF (by simp)) (hF (by simp)) with hKI | hKI
  · have hb' := A.algebras.monotone hKI hb
    rw [hη.localised _ hKb (hd.mono_left hKI) b hb,
      hη.localised _ hρ.bounded hd _ (hρ.endo _ hρ.bounded le_rfl b hb')]
  · rw [hρ.localised _ hKb hKI b hb]
    rcases le_or_disjoint_ofIoo hKb hcd (hF (by simp)) (hF (by simp)) with hKC | hKC
    · exact hρ.localised _ hη.bounded hd.symm _
        (hη.endo _ hη.bounded le_rfl b (A.algebras.monotone hKC hb))
    · rw [hη.localised _ hKb hKC b hb, hρ.localised _ hKb hKI b hb]

/-- A net with a scalar arc algebra has charge cancellation: every endomorphism fixes scalars. -/
private theorem hasChargeCancellation_of_scalar
    (hA : ∀ (J : ProperArc), ∀ a ∈ A.algebras J, ∃ z : ℂ, a = z • 1) :
    A.HasChargeCancellation := by
  intro ρ I hρ _
  refine ⟨id, I, 1, isLocalisedIn_id _ I hρ.bounded, isTransportable_id _, by simp,
    fun J hJ a ha ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hA J a ha
  rw [id_eq, mul_one, one_mul, hρ.rep.map_smul J hJ z 1 (one_mem _), hρ.rep.map_one]

/-- A transporter of `ρ` from `I` to a disjoint arc `C` lies in the dual algebra of the two arcs. -/
private theorem exists_transporter {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I C : ProperArc}
    (hρ : A.IsLocalisedIn ρ I) (hρt : A.IsTransportable ρ) (hC : C.IsBounded)
    (hd : Disjoint (I : Set (OnePoint ℝ)) C) :
    ∃ u ∈ A.twoArcDual I C, u ∈ unitary (H →L[ℂ] H) ∧ ∀ a ∈ A.algebras I, u * ρ a = a * u := by
  obtain ⟨ρ₁, u, hρ₁, hu, hi⟩ := hρt C hC
  refine ⟨u, mem_twoArcDual_iff.2 fun K hK hKI hKC y hy ↦ ?_, hu, fun a ha ↦ ?_⟩
  · have h := hi K hK y hy
    rw [hρ.localised K hK hKI y hy, hρ₁.localised K hK hKC y hy] at h
    exact h.symm
  · rw [hi I hρ.bounded a ha, hρ₁.localised I hρ.bounded hd a ha]

/-- In the picture of the spatial split the algebra of `I` and `C` commutes with `y ⊗ 1` for `y` in
the algebra of an arc disjoint from `I`. The arc may meet `C`. -/
private theorem commute_map_one {I C K : ProperArc} {W : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hW : ∀ x ∈ A.algebras I, ∀ y ∈ A.algebras C,
      W.conjStarAlgEquiv (x * y) = HilbertTensor.map x y)
    (hK : Disjoint (K : Set (OnePoint ℝ)) I) {y g : H →L[ℂ] H} (hy : y ∈ A.algebras K)
    (hg : g ∈ A.twoArcAlgebra I C) :
    HilbertTensor.map y 1 * W.conjStarAlgEquiv g =
      W.conjStarAlgEquiv g * HilbertTensor.map y 1 := by
  obtain ⟨t, ht⟩ := EquivLike.surjective W.conjStarAlgEquiv (HilbertTensor.map y 1)
  have hmem : t ∈ centralizer (A.algebras I ∪ A.algebras C : Set (H →L[ℂ] H)) := by
    rintro x (hx | hx) <;> apply EquivLike.injective W.conjStarAlgEquiv <;>
      rw [map_mul, map_mul, ht]
    · rw [← mul_one x, hW x hx 1 (one_mem _)]
      refine HilbertTensor.ext_tmul fun v w ↦ ?_
      simpa using congr(HilbertTensor.tmul ($((A.locality hK y hy x hx).eq.symm) v) w)
    · rw [← one_mul x, hW 1 (one_mem _) x hx]
      exact HilbertTensor.ext_tmul fun v w ↦ by simp
  rw [← SetLike.mem_coe, coe_twoArcAlgebra] at hg
  rw [← ht, ← map_mul, ← map_mul, hg t hmem]

/-- Finite two-interval index gives charge cancellation, for a rotation covariant, Haag dual and
strongly additive net with the split property on a separable space. No positivity of the energy and
no theorem on modular groups enters. `module: rigidity-from-finite-index.main` -/
theorem HasFiniteTwoIntervalIndex.hasChargeCancellation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A : CircleNet H} (hi : A.HasFiniteTwoIntervalIndex)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty) : A.HasChargeCancellation := by
  by_cases hA : ∃ I : ProperArc, ∀ a ∈ A.algebras I, ∃ z : ℂ, a = z • 1
  · obtain ⟨I₀, hI₀⟩ := hA
    exact hasChargeCancellation_of_scalar (hadd.forall_scalar_of_scalar A hR I₀ hI₀)
  push Not at hA
  intro ρ I hρ hρt
  obtain ⟨a₀, b₀, hab, rfl⟩ := hρ.bounded.eq_ofIoo
  have hbc : b₀ < b₀ + 1 := by linarith
  have hcd : b₀ + 1 < b₀ + 2 := by linarith
  have hC := ProperArc.isBounded_ofIoo _ _ hcd
  have hcl := disjoint_closure_ofIoo hab hbc hcd
  have hIC := hcl.mono subset_closure subset_closure
  -- the expectation, its basis, the spatial split and the canonical endomorphism `γ`
  obtain ⟨E, hE, c, hc, hb⟩ := hi _ _ hρ.bounded hC hcl
  obtain ⟨s, hsI, hss, -⟩ := hs.exists_isometries A hA (.ofIoo a₀ b₀ hab)
  obtain ⟨m, hm⟩ := hE.exists_basis hc hb (fun n ↦ A.left_le_twoArcAlgebra _ _ (hsI n)) hss
  obtain ⟨W, hW⟩ := hs.hasSpatialSplit A hR hadd hH _ _ hcl
  obtain ⟨hγN, hγ₁, -, -, hγmul, hγstar, -⟩ := hE.canonical_hom hm
  obtain ⟨hwN, hw, hγw⟩ := hE.canonical_isometry hm
  obtain ⟨η, Z, hη, hηt, hηI, hηK⟩ := hi.exists_localised hR hH hadd hs hA hab hbc hcd W hE hm hW hC
  obtain ⟨u, huM, hu, huρ⟩ := exists_transporter hρ hρt hC hIC
  set γ : (H →L[ℂ] H) → (H →L[ℂ] H) := fun a ↦ E (star m * a * m)
  set w := E (star m)
  have hIM {x : H →L[ℂ] H} (hx : x ∈ A.algebras (.ofIoo a₀ b₀ hab)) :=
    A.left_le_twoArcAlgebra (.ofIoo a₀ b₀ hab) (.ofIoo (b₀ + 1) (b₀ + 2) hcd) hx
  have huu : star (γ u) * γ u = 1 := by
    rw [← hγstar u huM, ← hγmul _ (star_mem huM) u huM, Unitary.star_mul_self_of_mem hu]
    exact hγ₁
  have huu' : γ u * star (γ u) = 1 := by
    rw [← hγstar u huM, ← hγmul u huM _ (star_mem huM), Unitary.mul_star_self_of_mem hu]
    exact hγ₁
  have hgN := mul_mem (star_mem (hγN u huM)) hwN
  have hg : star (star (γ u) * w) * (star (γ u) * w) = 1 := by
    rw [star_mul, star_star, mul_assoc, ← mul_assoc (γ u), huu', one_mul, hw]
  obtain ⟨T, hT, hTi⟩ := exists_isometry A.vacuum_norm Z W hg
  refine ⟨η, _, T, hη, hηt, hT, fun J hJ a ha ↦ ?_⟩
  rw [comp_comm_of_disjoint hadd hρ hη hIC hJ ha]
  -- extend the relation from the arcs that miss the end points of `I`
  obtain ⟨L, hL, hIL, hCL⟩ := ProperArc.exists_bounded_superarc hρ.bounded hC
  obtain ⟨M, hM, hLM, hJM⟩ := ProperArc.exists_bounded_superarc hL hJ
  refine intertwines_of_finite (F := {(a₀ : OnePoint ℝ), (b₀ : OnePoint ℝ)}) hadd (by simp)
    ((hη.comp hρ (hCL.trans hLM) (hIL.trans hLM) hM).rep.mono (singleton_subset_iff.2 hM)) hT
    (fun K hKM hK x hx ↦ ?_) a (A.algebras.monotone hJM ha)
  have hKb : K.IsBounded := fun h ↦ hM (closure_mono hKM h)
  refine hTi (η (ρ x)) x ?_
  rcases le_or_disjoint_ofIoo hKb hab (disjoint_right.1 hK (by simp))
    (disjoint_right.1 hK (by simp)) with hKI | hKI
  · have hx' := A.algebras.monotone hKI hx
    have hxM := hE.le (hIM hx')
    have hρx := hρ.endo _ hρ.bounded le_rfl x hx'
    have hρxM := hE.le (hIM hρx)
    have h₁ : γ u * γ (ρ x) = γ x * γ u := by
      rw [← hγmul u huM _ hρxM, ← hγmul x hxM u huM, huρ x hx']
    have h₂ : γ (ρ x) * (star (γ u) * w) = star (γ u) * w * x := by
      calc γ (ρ x) * (star (γ u) * w) = star (γ u) * (γ u * γ (ρ x)) * (star (γ u) * w) := by
            rw [← mul_assoc (star (γ u)), huu, one_mul]
        _ = star (γ u) * (γ x * w) := by
            rw [h₁]
            simp only [mul_assoc]
            rw [← mul_assoc (γ u), huu', one_mul]
        _ = star (γ u) * w * x := by rw [hγw x (hIM hx'), mul_assoc]
    have h₃ := hW x hx' 1 (one_mem _)
    rw [mul_one] at h₃
    rw [hηI _ hρx, ← h₃, ← map_mul, ← map_mul]
    exact congrArg _ h₂
  · rw [hρ.localised K hKb hKI x hx, hηK K hKb hKI x hx]
    exact commute_map_one hW hKI hx hgN

end CftAnyons.CircleNet
