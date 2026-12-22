/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.TwoCopyTransition

/-!
# A unitary to two copies of a net from two extension diffeomorphisms

On a Haag dual, spatially split net, let two diffeomorphisms carry two separated arcs onto the
complement of a middle arc. Their implementers turn the split unitary into one that takes the
algebra of the middle arc into the tensor product of its two copies. Transported by an implementer,
this conjugation depends only on the values of the diffeomorphism on the middle arc.
-/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem tensor_mul (a a' b b' : H →L[ℂ] H) :
    HilbertTensor.map a b * HilbertTensor.map a' b' = HilbertTensor.map (a * a') (b * b') :=
  HilbertTensor.ext_tmul fun x y ↦ by simp

/-- The tensor product of two unitaries conjugates factorwise. -/
private theorem exists_tensor_conj (u₁ u₂ : unitary (H →L[ℂ] H)) :
    ∃ V : H ⊗̂ H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ a b : H →L[ℂ] H,
      V.conjStarAlgEquiv (HilbertTensor.map a b) =
        HilbertTensor.map ((u₁ : H →L[ℂ] H) * a * star (u₁ : H →L[ℂ] H))
          ((u₂ : H →L[ℂ] H) * b * star (u₂ : H →L[ℂ] H)) := by
  let V : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
    ⟨HilbertTensor.map u₁ u₂, HilbertTensor.map_mem_unitary u₁.property u₂.property⟩
  refine ⟨Unitary.linearIsometryEquiv V, fun a b ↦ ?_⟩
  change HilbertTensor.map (u₁ : H →L[ℂ] H) (u₂ : H →L[ℂ] H) * HilbertTensor.map a b *
    star (HilbertTensor.map (u₁ : H →L[ℂ] H) (u₂ : H →L[ℂ] H)) = _
  rw [HilbertTensor.star_map, tensor_mul, tensor_mul]

/-- A unitary conjugates an operator that commutes with it trivially. -/
private theorem conj_eq_of_commute (u : unitary (H →L[ℂ] H)) {a : H →L[ℂ] H}
    (h : Commute (u : H →L[ℂ] H) a) : (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) = a := by
  rw [h.eq, mul_assoc, Unitary.mul_star_self_of_mem u.property, mul_one]

/-- Conjugation does not see a phase, nor a right factor that commutes with the argument. -/
private theorem conj_eq_of_eq_smul_mul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {u v w x : K →L[ℂ] K} {c : ℂ} (hc : c * star c = 1) (hw : w * star w = 1)
    (hu : u = c • (v * w)) (hx : Commute w x) : u * x * star u = v * x * star v := by
  rw [hu, star_smul, star_mul, smul_mul_assoc, smul_mul_smul_comm, hc, one_smul]
  calc v * w * x * (star w * star v) = v * (w * x) * star w * star v := by noncomm_ring
    _ = v * x * (w * star w) * star v := by rw [hx.eq]; noncomm_ring
    _ = v * x * star v := by rw [hw, mul_one]

/-- On a Haag dual, spatially split net with tensor commutation at `J`, two extension
diffeomorphisms give a unitary to two copies: `L₁` goes to the first copy, `L₂` to the second, and
`J` into the tensor product of its two copies. `module: two-copy-transition.from_extensions` -/
theorem exists_twoCopy_of_extensions (A : CircleNet H) (hHD : A.IsHaagDual) (hS : A.HasSpatialSplit)
    (U : circleDiffeoGroup → unitary (H →L[ℂ] H))
    (hU : LocalImplementers A circleDiffeoGroup U)
    (J K₁ K₂ L₁ L₂ B₁ B₂ : ProperArc) (hT : A.HasTomitaAt J)
    (hK : Disjoint (closure (K₁ : Set (OnePoint ℝ))) (closure (K₂ : Set (OnePoint ℝ))))
    (hJ₁ : Disjoint (J : Set (OnePoint ℝ)) K₁) (hJ₂ : Disjoint (J : Set (OnePoint ℝ)) K₂)
    (hL₁ : L₁ ≤ K₁) (hL₂ : L₂ ≤ K₂) (g₁ g₂ : circleDiffeoGroup)
    (h₁ : K₁.map g₁.val = J.compl) (h₂ : K₂.map g₂.val = J.compl)
    (hB₁ : closure {p | g₁.val p ≠ p} ⊆ (B₁ : Set (OnePoint ℝ)))
    (hB₂ : closure {p | g₂.val p ≠ p} ⊆ (B₂ : Set (OnePoint ℝ)))
    (hd₁ : Disjoint (B₁ : Set (OnePoint ℝ)) L₁) (hd₂ : Disjoint (B₂ : Set (OnePoint ℝ)) L₂) :
    ∃ W : H ≃ₗᵢ[ℂ] H ⊗̂ H,
      (∀ a ∈ A.algebras L₁, W.conjStarAlgEquiv a = HilbertTensor.map a 1) ∧
      (∀ a ∈ A.algebras L₂, W.conjStarAlgEquiv a = HilbertTensor.map 1 a) ∧
      (∀ a ∈ A.algebras J, W.conjStarAlgEquiv a ∈
        vonNeumannTensor (A.algebras J) (A.algebras J)) := by
  obtain ⟨W₀, hW₀⟩ := hS K₁ K₂ hK
  have hl : ∀ c ∈ A.algebras K₁, W₀.conjStarAlgEquiv c = HilbertTensor.map c 1 :=
    fun c hc ↦ by simpa using hW₀ c hc 1 (one_mem _)
  have hr : ∀ c ∈ A.algebras K₂, W₀.conjStarAlgEquiv c = HilbertTensor.map 1 c :=
    fun c hc ↦ by simpa using hW₀ 1 (one_mem _) c hc
  obtain ⟨V, hV⟩ := exists_tensor_conj (U g₁) (U g₂)
  have hVl (c : H →L[ℂ] H) : V.conjStarAlgEquiv (HilbertTensor.map c 1) =
      HilbertTensor.map ((U g₁ : H →L[ℂ] H) * c * star (U g₁ : H →L[ℂ] H)) 1 := by
    rw [hV, conj_eq_of_commute (U g₂) (Commute.one_right _)]
  have hVr (c : H →L[ℂ] H) : V.conjStarAlgEquiv (HilbertTensor.map 1 c) =
      HilbertTensor.map 1 ((U g₂ : H →L[ℂ] H) * c * star (U g₂ : H →L[ℂ] H)) := by
    rw [hV, conj_eq_of_commute (U g₁) (Commute.one_right _)]
  have hW (a : H →L[ℂ] H) : (W₀.trans V).conjStarAlgEquiv a =
      V.conjStarAlgEquiv (W₀.conjStarAlgEquiv a) := rfl
  refine ⟨W₀.trans V, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · rw [hW, hl a (A.algebras.monotone hL₁ ha), hVl,
      conj_eq_of_commute _ (A.locality hd₁ _ (hU.local_mem _ _ hB₁) a ha)]
  · rw [hW, hr a (A.algebras.monotone hL₂ ha), hVr,
      conj_eq_of_commute _ (A.locality hd₂ _ (hU.local_mem _ _ hB₂) a ha)]
  · have hD : (A.algebras J.compl).commutant = A.algebras J := by
      rw [← hHD J.compl, ProperArc.compl_compl]
    rw [CircleNet.HasTomitaAt, hD] at hT
    rw [← hT, VonNeumannAlgebra.mem_commutant_iff]
    intro X hX
    refine (mem_vonNeumannTensor_iff.mp hX _ (fun d hd ↦ ?_) fun d hd ↦ ?_).symm.eq
    · rw [← h₁] at hd
      obtain ⟨c, hc, rfl⟩ := (hU.covariant g₁ K₁).ge hd
      rw [hW, ← hVl, ← hl c hc]
      exact ((Commute.symm (A.locality hJ₁ a ha c hc)).map W₀.conjStarAlgEquiv).map
        V.conjStarAlgEquiv
    · rw [← h₂] at hd
      obtain ⟨c, hc, rfl⟩ := (hU.covariant g₂ K₂).ge hd
      rw [hW, ← hVr, ← hr c hc]
      exact ((Commute.symm (A.locality hJ₂ a ha c hc)).map W₀.conjStarAlgEquiv).map
        V.conjStarAlgEquiv

/-- On an inner continuous net the implementer of a diffeomorphism that fixes an arc pointwise
commutes with the algebra of the arc. -/
private theorem commute_of_fix {A : CircleNet H} {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hIC : A.IsInnerContinuous) (hU : LocalImplementers A circleDiffeoGroup U)
    {n : circleDiffeoGroup} {J : ProperArc} (hn : ∀ p ∈ (J : Set (OnePoint ℝ)), n.val p = p)
    {a : H →L[ℂ] H} (ha : a ∈ A.algebras J) : Commute (U n : H →L[ℂ] H) a := by
  have hsub : closure {p | n.val p ≠ p} ⊆ (J : Set (OnePoint ℝ))ᶜ :=
    J.isOpen.isClosed_compl.closure_subset_iff.mpr fun p hp hJ ↦ hp (hn p hJ)
  rw [← SetLike.mem_coe, hIC J] at ha
  refine ha _ fun b hb ↦ ?_
  simp only [mem_iUnion] at hb
  obtain ⟨K, hK, hb⟩ := hb
  have hmem := hU.local_mem n K.compl (hsub.trans (by
    rw [ProperArc.coe_compl, interior_compl]
    exact compl_subset_compl.mpr hK))
  exact (A.locality K.disjoint_compl b hb _ hmem).eq

/-- Let `W` take the algebra of `J` into the tensor product of its two copies. Transported by a
diffeomorphism `g`, its conjugation on the algebra of `g J` depends only on `g` on `J`.
`module: two-copy-transition.middle_agrees` -/
theorem twoCopy_middle_agrees (A : CircleNet H) (hIC : A.IsInnerContinuous)
    (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) (hU : LocalImplementers A circleDiffeoGroup U)
    (J : ProperArc) (W : H ≃ₗᵢ[ℂ] H ⊗̂ H)
    (hW : ∀ a ∈ A.algebras J, W.conjStarAlgEquiv a ∈ vonNeumannTensor (A.algebras J) (A.algebras J))
    (g k : circleDiffeoGroup) (hgk : EqOn g.val k.val (J : Set (OnePoint ℝ)))
    (a : H →L[ℂ] H) (ha : a ∈ A.algebras (J.map g.val)) :
    let T (g : circleDiffeoGroup) : H ⊗̂ H →L[ℂ] H ⊗̂ H :=
      HilbertTensor.map (U g : H →L[ℂ] H) (U g : H →L[ℂ] H)
    T g * W.conjStarAlgEquiv (star (U g : H →L[ℂ] H) * a * (U g : H →L[ℂ] H)) * star (T g) =
      T k * W.conjStarAlgEquiv (star (U k : H →L[ℂ] H) * a * (U k : H →L[ℂ] H)) * star (T k) := by
  intro T
  have hfix : ∀ p ∈ (J : Set (OnePoint ℝ)), (k⁻¹ * g).val p = p := by
    intro p hp
    change k.val.symm (g.val p) = p
    rw [hgk hp, Homeomorph.symm_apply_apply]
  obtain ⟨z, hz, hzu⟩ := hU.projective_mul k (k⁻¹ * g)
  rw [mul_inv_cancel_left] at hzu
  set w : H →L[ℂ] H := (U (k⁻¹ * g)).val
  have hww : w * star w = 1 := Unitary.mul_star_self_of_mem (U (k⁻¹ * g)).property
  have hcomm : ∀ d ∈ A.algebras J, Commute w d := fun d hd ↦ commute_of_fix hIC hU hfix hd
  have hc : star z * z = 1 := by simp [Complex.conj_mul', hz]
  have hu : (U g : H →L[ℂ] H) = star z • ((U k : H →L[ℂ] H) * w) := by
    rw [hzu, smul_smul, hc, one_smul]
  obtain ⟨b, hb, rfl⟩ := (hU.covariant g J).ge ha
  have hinv (h : circleDiffeoGroup) : star (U h : H →L[ℂ] H) *
      ((U h : H →L[ℂ] H) * b * star (U h : H →L[ℂ] H)) * (U h : H →L[ℂ] H) = b := by
    have h₁ : star (U h : H →L[ℂ] H) * (U h : H →L[ℂ] H) = 1 :=
      Unitary.star_mul_self_of_mem (U h).property
    calc _ = star (U h : H →L[ℂ] H) * (U h : H →L[ℂ] H) * b *
          (star (U h : H →L[ℂ] H) * (U h : H →L[ℂ] H)) := by noncomm_ring
      _ = b := by rw [h₁, one_mul, mul_one]
  have hub := conj_eq_of_eq_smul_mul (by rwa [star_star]) hww hu (hcomm b hb)
  dsimp only
  rw [hinv g, hub, hinv k]
  refine conj_eq_of_eq_smul_mul (c := star z * star z) (w := HilbertTensor.map w w) ?_ ?_ ?_ ?_
  · rw [star_mul, star_star, mul_mul_mul_comm, hc, one_mul]
  · rw [HilbertTensor.star_map, tensor_mul, hww, HilbertTensor.map_one]
  · refine HilbertTensor.ext_tmul fun x y ↦ ?_
    simp [T, hu, smul_smul]
  · refine mem_vonNeumannTensor_iff.mp (hW b hb) _ (fun d hd ↦ ?_) fun d hd ↦ ?_
    · rw [Commute, SemiconjBy, tensor_mul, tensor_mul, one_mul, mul_one, (hcomm d hd).eq]
    · rw [Commute, SemiconjBy, tensor_mul, tensor_mul, one_mul, mul_one, (hcomm d hd).eq]

end CftAnyons
