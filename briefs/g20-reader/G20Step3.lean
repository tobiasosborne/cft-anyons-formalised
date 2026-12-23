import CftAnyons.Results.Nets.IntertwinerSlices
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.ForMathlib.VonNeumannAlgebra
import CftAnyons.Defs.TypeIFactor
open Set Filter Topology ContinuousLinearMap
open scoped CftAnyons.HilbertTensor
namespace CftAnyons
namespace CircleNet

/-! ### Slices of an operator on the tensor square -/

section Slices

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The slice of an operator on `H ⊗ H` between the vectors `η` and `ζ` of the second factor. -/
private noncomputable def slice (X : H ⊗̂ H →L[ℂ] H ⊗̂ H) (η ζ : H) : H →L[ℂ] H :=
  adjoint (HilbertTensor.tmul.flip η) ∘L X ∘L HilbertTensor.tmul.flip ζ

private theorem inner_slice (X : H ⊗̂ H →L[ℂ] H ⊗̂ H) (η ζ ξ ξ' : H) :
    inner ℂ ξ (slice X η ζ ξ') =
      inner ℂ (HilbertTensor.tmul ξ η) (X (HilbertTensor.tmul ξ' ζ)) := by
  simp [slice, adjoint_inner_right]

/-- An operator all of whose slices vanish is zero. -/
private theorem eq_zero_of_slice {X : H ⊗̂ H →L[ℂ] H ⊗̂ H} (h : ∀ η ζ, slice X η ζ = 0) : X = 0 :=
  HilbertTensor.ext_tmul fun ξ' ζ ↦ HilbertTensor.ext_inner_left fun ξ η ↦ by
    rw [← inner_slice, h]; simp

/-- Slices keep an intertwining relation in the first factor. -/
private theorem slice_mul {X : H ⊗̂ H →L[ℂ] H ⊗̂ H} {c d : H →L[ℂ] H}
    (h : X * HilbertTensor.map c 1 = HilbertTensor.map d 1 * X) (η ζ : H) :
    slice X η ζ * c = d * slice X η ζ := by
  refine ContinuousLinearMap.ext fun ξ' ↦ ext_inner_left ℂ fun ξ ↦ ?_
  have h' : X (HilbertTensor.tmul (c ξ') ζ) =
      HilbertTensor.map d 1 (X (HilbertTensor.tmul ξ' ζ)) := by
    simpa using congr($h (HilbertTensor.tmul ξ' ζ))
  calc inner ℂ ξ (slice X η ζ (c ξ'))
      = inner ℂ (HilbertTensor.map (adjoint d) (adjoint 1) (HilbertTensor.tmul ξ η))
          (X (HilbertTensor.tmul ξ' ζ)) := by
        rw [inner_slice, h', ← HilbertTensor.adjoint_map, adjoint_inner_left]
    _ = inner ℂ (adjoint d ξ) (slice X η ζ ξ') := by
        rw [inner_slice, HilbertTensor.map_tmul, ← star_eq_adjoint 1, star_one, one_apply_eq_self]
    _ = inner ℂ ξ (d (slice X η ζ ξ')) := adjoint_inner_left _ _ _

end Slices

/-- A proper arc that misses the finite boundary of a bounded arc lies in it or is disjoint from
it. -/
private theorem exists_finite_le_or_disjoint {I : ProperArc} (hI : I.IsBounded) :
    ∃ F : Set (OnePoint ℝ), F.Finite ∧ ∀ K : ProperArc, Disjoint (K : Set (OnePoint ℝ)) F →
      K ≤ I ∨ Disjoint (K : Set (OnePoint ℝ)) I := by
  obtain ⟨a, b, hab, rfl⟩ := hI.eq_ofIoo
  refine ⟨{(a : OnePoint ℝ), (b : OnePoint ℝ)}, by simp, fun K hK ↦ ?_⟩
  -- on `K` the interval agrees with its closure
  have key : ∀ z ∈ (K : Set (OnePoint ℝ)), z ∈ closure (ProperArc.ofIoo a b hab : Set _) →
      z ∈ (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) := by
    intro z hzK hz
    rw [ProperArc.coe_ofIoo] at hz ⊢
    obtain ⟨t, ht, rfl⟩ := closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image OnePoint.continuous_coe).isClosed hz
    have hne := disjoint_left.1 hK hzK
    simp only [mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe, not_or] at hne
    exact mem_image_of_mem _ ⟨ht.1.lt_of_ne' hne.1, ht.2.lt_of_ne hne.2⟩
  by_contra! h
  obtain ⟨x, hxK, hxI⟩ := not_subset.1 h.1
  obtain ⟨y, hyK, hyI⟩ := not_disjoint_iff.1 h.2
  obtain ⟨z, -, hz, hz'⟩ := K.isConnected.isPreconnected _ _ (ProperArc.ofIoo a b hab).isOpen
    isClosed_closure.isOpen_compl
    (fun z hz ↦ (em (z ∈ closure (ProperArc.ofIoo a b hab : Set _))).imp (key z hz) id)
    ⟨y, hyK, hyI⟩ ⟨x, hxK, fun hx ↦ hxI (key x hxK hx)⟩
  exact hz' (subset_closure hz)

/-- An operator in `A(I)` that intertwines two endomorphisms localised in `I` on `A(I)` intertwines
them on every bounded arc. -/
private theorem intertwines_of_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : CircleNet H} (hadd : A.IsStronglyAdditive) {I : ProperArc}
    {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : A.IsLocalisedIn ρ I) (hσ : A.IsLocalisedIn σ I)
    {S : H →L[ℂ] H} (hS : S ∈ A.algebras I) (hSi : ∀ a ∈ A.algebras I, S * ρ a = σ a * S)
    {J : ProperArc} (hJ : J.IsBounded) : ∀ a ∈ A.algebras J, S ∘L ρ a = σ a ∘L S := by
  obtain ⟨F, hF, hFI⟩ := exists_finite_le_or_disjoint hρ.bounded
  have hsub : ({J} : Set ProperArc) ⊆ {J | J.IsBounded} := singleton_subset_iff.2 hJ
  refine (hρ.rep.mono hsub).intertwines_of_generating (hσ.rep.mono hsub)
    (G := {K | K ≤ J ∧ Disjoint (K : Set (OnePoint ℝ)) F}) (fun K hK ↦ hK.1) ?_ ?_
  · rw [hadd.generated_off_finite J hF, iUnion_subtype]
    rfl
  · rintro K ⟨hKJ, hKF⟩ a ha
    rcases hFI K hKF with hK | hK
    · exact hSi a (A.algebras.monotone hK ha)
    · have hKb : K.IsBounded := fun h ↦ hJ (closure_mono hKJ h)
      rw [hρ.localised K hKb hK a ha, hσ.localised K hKb hK a ha]
      exact (A.locality hK a ha S hS).eq.symm


/-- 3.2, step 3: an element of the algebra of `I₁` and `I₂` that commutes with `ρ(A(I₁))`, for `ρ` localised in
`I₁` and irreducible on the line, lies in `A(I₂)`. -/
theorem mem_right_of_commute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} (hadd : A.IsStronglyAdditive)
    (hs : A.HasSpatialSplit) {I₁ I₂ : ProperArc}
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : A.IsLocalisedIn ρ I₁)
    (hirr : ∀ T : H →L[ℂ] H, (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, Commute T (ρ a)) →
      ∃ z : ℂ, T = z • 1) {T : H →L[ℂ] H} (hT : T ∈ A.twoArcAlgebra I₁ I₂)
    (hTi : ∀ a ∈ A.algebras I₁, T * ρ a = ρ a * T) : T ∈ A.algebras I₂ := by
  obtain ⟨W, hW⟩ := hs I₁ I₂ h₁₂
  have hW₁ (a : H →L[ℂ] H) (ha : a ∈ A.algebras I₁) :
      W.conjStarAlgEquiv a = HilbertTensor.map a 1 := by simpa using hW a ha 1 (one_mem _)
  have hW₂ (b : H →L[ℂ] H) (hb : b ∈ A.algebras I₂) :
      W.conjStarAlgEquiv b = HilbertTensor.map 1 b := by simpa using hW 1 (one_mem _) b hb
  set X := W.conjStarAlgEquiv T with hXdef
  have hX (a : H →L[ℂ] H) (ha : a ∈ A.algebras I₁) :
      X * HilbertTensor.map (ρ a) 1 = HilbertTensor.map (ρ a) 1 * X := by
    rw [← hW₁ _ (hρ.endo I₁ hρ.bounded le_rfl a ha), ← map_mul, ← map_mul, hTi a ha]
  -- `X` commutes with every `y` that commutes with both algebras
  have hXc (Y : H ⊗̂ H →L[ℂ] H ⊗̂ H) (h1 : ∀ a ∈ A.algebras I₁, HilbertTensor.map a 1 * Y = Y * HilbertTensor.map a 1)
      (h2 : ∀ b ∈ A.algebras I₂, HilbertTensor.map 1 b * Y = Y * HilbertTensor.map 1 b) : X * Y = Y * X := by
    have hmem : W.conjStarAlgEquiv.symm Y ∈
        centralizer (A.algebras I₁ ∪ A.algebras I₂ : Set (H →L[ℂ] H)) := by
      rintro b (hb | hb) <;>
      refine W.conjStarAlgEquiv.injective
        (show W.conjStarAlgEquiv (b * _) = W.conjStarAlgEquiv (_ * b) from ?_)
      · rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply, hW₁ b hb, h1 b hb]
      · rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply, hW₂ b hb, h2 b hb]
    rw [← SetLike.mem_coe, coe_twoArcAlgebra] at hT
    have h := congrArg W.conjStarAlgEquiv (hT _ hmem)
    rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hsl (η ζ : H) : ∃ z : ℂ, slice X η ζ = z • 1 := by
    have hS : slice X η ζ ∈ A.algebras I₁ := by
      rw [← SetLike.mem_coe, ← (A.algebras I₁).centralizer_centralizer]
      refine fun c hc ↦ (slice_mul (hXc _ (fun a ha ↦ ?_) fun b hb ↦ ?_) η ζ).symm
      · rw [HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, hc a ha]
      · rw [HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, one_mul, mul_one, one_mul, mul_one]
    exact hirr _ fun J hJ a ha ↦
      intertwines_of_mem hadd hρ hρ hS (fun a ha ↦ slice_mul (hX a ha) η ζ) hJ a ha
  -- so `X` commutes with every `c ⊗ 1`
  have hcomm (c : H →L[ℂ] H) : Commute (HilbertTensor.map c 1) X := by
    refine (HilbertTensor.ext_tmul fun ξ' ζ ↦ HilbertTensor.ext_inner_left fun ξ η ↦ ?_)
    obtain ⟨z, hz⟩ := hsl η ζ
    have e (ξ ξ' : H) : inner ℂ (HilbertTensor.tmul ξ η) (X (HilbertTensor.tmul ξ' ζ)) = z * inner ℂ ξ ξ' := by
      rw [← inner_slice, hz]; simp [inner_smul_right]
    have l : inner ℂ (HilbertTensor.tmul ξ η) (HilbertTensor.map c 1 (X (HilbertTensor.tmul ξ' ζ))) =
        inner ℂ (HilbertTensor.tmul (adjoint c ξ) η) (X (HilbertTensor.tmul ξ' ζ)) := by
      rw [← adjoint_inner_left, HilbertTensor.adjoint_map, HilbertTensor.map_tmul, ← star_eq_adjoint 1,
        star_one, one_apply_eq_self]
    change inner ℂ (HilbertTensor.tmul ξ η) (HilbertTensor.map c 1 (X (HilbertTensor.tmul ξ' ζ))) =
      inner ℂ (HilbertTensor.tmul ξ η) (X (HilbertTensor.map c 1 (HilbertTensor.tmul ξ' ζ)))
    rw [l, HilbertTensor.map_tmul, one_apply_eq_self, e, e, adjoint_inner_left]
  obtain ⟨d, hd⟩ := HilbertTensor.exists_eq_map_one_left hcomm
  have hd₂ : d ∈ A.algebras I₂ := by
    rw [← SetLike.mem_coe, ← (A.algebras I₂).centralizer_centralizer]
    intro c hc
    have h := hXc (HilbertTensor.map 1 c) (fun a _ ↦ by
      rw [HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, one_mul, mul_one, one_mul, mul_one])
      fun b hb ↦ by rw [HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, hc b hb]
    rw [hd, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, one_mul] at h
    have : Nontrivial H := ⟨A.vacuum, 0, fun h ↦ by simpa [h] using A.vacuum_norm⟩
    have h' : HilbertTensor.map (1 : H →L[ℂ] H) (c * d - d * c) = 0 := by
      refine HilbertTensor.ext_tmul fun x y ↦ ?_
      have := DFunLike.congr_fun h (HilbertTensor.tmul x y)
      rw [HilbertTensor.map_tmul, HilbertTensor.map_tmul, one_apply_eq_self] at this
      rw [HilbertTensor.map_tmul, one_apply_eq_self, sub_apply, map_sub, ← this, sub_self, zero_apply]
    exact sub_eq_zero.1 ((HilbertTensor.map_eq_zero_iff.1 h').resolve_left one_ne_zero)
  have h5 : W.conjStarAlgEquiv T = W.conjStarAlgEquiv d := by rw [hW₂ d hd₂]; exact hd
  have : T = d := W.conjStarAlgEquiv.injective h5
  exact this ▸ hd₂

end CircleNet
end CftAnyons
#print axioms CftAnyons.CircleNet.mem_right_of_commute
