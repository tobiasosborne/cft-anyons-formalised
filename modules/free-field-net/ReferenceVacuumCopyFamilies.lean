import CftAnyons.Defs.LocalRigidity
import CftAnyons.Defs.PastedRepresentation
import CftAnyons.Defs.SpatialArcRepresentations
import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Nets.PastedRepresentation
import CftAnyons.Results.Nets.ShortArcExtension
import CftAnyons.Results.Nets.SingleCellTransport
import CftAnyons.Results.Nets.VacuumFromConjugate

/-! Test for `modules/free-field-net/proposal.md`, not part of the library: the file of `reference-vacuum-copy` with
`HasSpatialArcRepresentations` replaced by `HasSpatialArcFamilies`. The only change of a proof is in `criterion`. -/

open Set
open scoped OnePoint

namespace CftAnyons.CircleNet
open ContinuousLinearMap
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The weaker form of `HasSpatialArcRepresentations`: it speaks only of the maps that belong to a locally normal
family on all proper arcs. -/
def HasSpatialArcFamilies (A : CircleNet H) : Prop :=
  ∀ π : ProperArc → (H →L[ℂ] H) → (H →L[ℂ] H), A.IsLocallyNormalFamily univ π →
    ∀ I : ProperArc, ∃ V ∈ unitary (H →L[ℂ] H), ∀ a ∈ A.algebras I, π I a = V * a * star V

/-- PROVED. The present hypothesis implies the weaker one. -/
theorem HasSpatialArcRepresentations.hasSpatialArcFamilies {A : CircleNet H}
    (hA : A.HasSpatialArcRepresentations) : A.HasSpatialArcFamilies :=
  fun π hπ I ↦ hA I (π I) (hπ.rep I (mem_univ I))

/-- PROVED. The rule for a target isometric to the space of the net. -/
theorem HasSpatialArcFamilies.exists_equiv {A : CircleNet H} (hA : A.HasSpatialArcFamilies)
    (e : H ≃ₗᵢ[ℂ] K) {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : A.IsLocallyNormalFamily univ π) (I : ProperArc) :
    ∃ V : H ≃ₗᵢ[ℂ] K, ∀ a ∈ A.algebras I,
      π I a = (V : H →L[ℂ] K) ∘L a ∘L (V.symm : K →L[ℂ] H) := by
  obtain ⟨u, hu, hq⟩ := hA _ (hπ.starAlgHom_comp (StarAlgHom.ofClass e.symm.conjStarAlgEquiv)
    ((IsNormalOn.id univ).comp_clm (e.symm : K →L[ℂ] H) (e : H →L[ℂ] K))) I
  let U := Unitary.linearIsometryEquiv ⟨u, hu⟩
  have hU (x : H) : U.symm x = star u x := rfl
  have hU' (x : H) : U x = u x := rfl
  refine ⟨U.trans e, fun a ha ↦ ?_⟩
  have h : e.symm.conjStarAlgEquiv (π I a) = u * a * star u := hq a ha
  ext x
  have hx := congrArg (fun T : H →L[ℂ] H ↦ e (T (e.symm x))) h
  simpa [hU, hU'] using hx

end CftAnyons.CircleNet

namespace CftAnyons

open scoped HilbertTensor

/-- For at least three cuts, infinity lies off the closure of some cell enlarged by the middles at
its two ends. -/
private theorem exists_cell_off_infty {n : ℕ} [NeZero n] {x r : Fin n → ℝ}
    (hx : IsCircleCuts x r) (hn : 3 ≤ n) :
    ∃ i, ∞ ∉ circleTurnPoint '' Icc (x i - r i) (nextCut x i + r (i + 1)) := by
  -- The ends of the middles increase with the cut.
  have step (m : ℕ) (hm : m + 1 < n) : nextCut x ⟨m, by omega⟩ = x ⟨m + 1, hm⟩ ∧
      (⟨m, by omega⟩ + 1 : Fin n) = ⟨m + 1, hm⟩ := by
    have h : (⟨m, by omega⟩ + 1 : Fin n) = ⟨m + 1, hm⟩ :=
      Fin.ext (Fin.val_add_one_of_lt' hm)
    exact ⟨by rw [nextCut, ite_eq_left hm, h], h⟩
  have gap (m : ℕ) (hm : m + 1 < n) :
      x ⟨m, by omega⟩ + r ⟨m, by omega⟩ < x ⟨m + 1, hm⟩ - r ⟨m + 1, hm⟩ := by
    have h := hx.gap ⟨m, by omega⟩
    rwa [(step m hm).1, (step m hm).2] at h
  have mono (m : ℕ) (h₂ : 2 ≤ m) : ∀ hm : m < n,
      x ⟨2, by omega⟩ - r ⟨2, by omega⟩ ≤ x ⟨m, hm⟩ - r ⟨m, hm⟩ ∧
        x ⟨2, by omega⟩ + r ⟨2, by omega⟩ ≤ x ⟨m, hm⟩ + r ⟨m, hm⟩ := by
    induction m, h₂ using Nat.le_induction with
    | base => exact fun _ ↦ ⟨le_rfl, le_rfl⟩
    | succ m _ ih =>
      intro hm
      have h := ih (by omega)
      constructor <;> linarith [gap m hm, hx.pos ⟨m, by omega⟩, hx.pos ⟨m + 1, hm⟩]
  have hl : (⟨n - 1, by omega⟩ + 1 : Fin n) = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Fin.val_zero,
      show n - 1 + 1 = n by omega, Nat.mod_self]
  have hnl : nextCut x ⟨n - 1, by omega⟩ = x 0 + 1 := by
    rw [nextCut, ite_eq_right (by simp only; omega)]
  have glast := hx.gap ⟨n - 1, by omega⟩
  by_contra! hall
  -- The enlarged cells `0` and `1` meet in the middle of the cut `1` only.
  obtain ⟨t, ht, ht'⟩ := hall ⟨0, by omega⟩
  obtain ⟨t', hs, hs'⟩ := hall ⟨1, by omega⟩
  obtain ⟨w, hw, hw'⟩ := hall ⟨n - 1, by omega⟩
  rw [(step 0 (by omega)).1, (step 0 (by omega)).2] at ht
  rw [(step 1 (by omega)).1, (step 1 (by omega)).2] at hs
  rw [hnl, hl] at hw glast
  have h₀ : (⟨0, by omega⟩ : Fin n) = 0 := rfl
  have g₀ := gap 0 (by omega)
  have g₁ := gap 1 (by omega)
  have hm := mono (n - 1) (by omega) (by omega)
  have p₀ := hx.pos 0
  have p₁ := hx.pos ⟨1, by omega⟩
  have p₂ := hx.pos ⟨2, by omega⟩
  simp only [h₀, zero_add, Nat.reduceAdd] at *
  obtain rfl : t = t' := circleTurnPoint_injOn_Ico (x 0 - r 0)
    ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ (ht'.trans hs'.symm)
  -- The enlarged cell `n - 1` lies strictly between this middle and its next copy.
  have hlt : t < w := by linarith [ht.2, hw.1]
  exact hlt.ne' (circleTurnPoint_injOn_Ico t ⟨hlt.le, by linarith [hs.1, hw.2]⟩
    ⟨le_rfl, by linarith⟩ (hw'.trans ht'.symm))

namespace CircleNet

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}

/-- The criterion for sectors holds for the line restriction of every locally normal family on the
whole circle, on a space that is isometric to the space of the net.
`module: reference-vacuum-copy.criterion` -/
theorem IsLocallyNormalFamily.criterion (hA : A.HasSpatialArcFamilies) (e : H ≃ₗᵢ[ℂ] K)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (h : A.IsLocallyNormalFamily univ π)
    {lam : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hlam : ∀ I : ProperArc, I.IsBounded → EqOn lam (π I) (A.algebras I)) (I : ProperArc) :
    ∃ V : H ≃ₗᵢ[ℂ] K, ∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I →
      ∀ a ∈ A.algebras J, lam a = (V : H →L[ℂ] K) ∘L a ∘L (V.symm : K →L[ℂ] H) := by
  obtain ⟨V, hV⟩ := hA.exists_equiv e h I.compl
  refine ⟨V, fun J hJ hd a ha ↦ ?_⟩
  have hle := ProperArc.le_compl_of_disjoint hd
  rw [hlam J hJ ha, h.compatible J (mem_univ _) _ (mem_univ _) hle a ha,
    hV a (A.algebras.monotone hle ha)]

variable {n : ℕ} [NeZero n] {x r : Fin n → ℝ}

/-- A pasted representation contains the vacuum representation, if infinity lies off the closure of
some cell enlarged by the middles at its two ends: an isometry intertwines the net with it on every
proper arc. `module: reference-vacuum-copy.vacuum` -/
theorem IsPasted.exists_vacuum_isometry_of_cell {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hadd : A.IsStronglyAdditive) (hinner : A.IsInnerContinuous)
    (hrigid : A.HasLocalRigidity) (hspatial : A.HasSpatialArcFamilies)
    (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    (h : A.IsPasted x r W π) (i : Fin n)
    (hi : ∞ ∉ circleTurnPoint '' Icc (x i - r i) (nextCut x i + r (i + 1))) :
    ∃ S : H →L[ℂ] HilbertTensorPow H n, S.adjoint ∘L S = 1 ∧
      ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L a := by
  -- One map on the line, and the sector of the net that it contains.
  obtain ⟨lam, hlam, hπ⟩ := (h.family.mono (subset_univ {I | I.IsBounded})).exists_line
  obtain ⟨e⟩ : Nonempty (HilbertTensorPow H n ≃ₗᵢ[ℂ] H) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact HilbertTensorPow.exists_equiv_of_square (W 0) m
  obtain ⟨ρ, I₀, S₀, -, -, hS₀, hinter, hconj⟩ := hrigid.exists_of_criterion lam hlam
    fun I _ ↦ h.family.criterion hspatial e.symm hπ I
  -- The four chart points of the cell.
  have p₁ := hx.pos i
  have p₂ := hx.pos (i + 1)
  have g := hx.gap i
  obtain ⟨k, hk₁, hk₂⟩ := exists_int_of_infty_notMem (by linarith) hi
  have h₁₂ := tan_turn_lt hk₁ (show x i - r i < x i + r i by linarith) (by linarith)
  have h₂₃ := tan_turn_lt (k := k) (by linarith) g (by linarith)
  have h₃₄ := tan_turn_lt (by linarith)
    (show nextCut x i - r (i + 1) < nextCut x i + r (i + 1) by linarith) hk₂
  have c₁₂ : (ProperArc.ofIoo _ _ h₁₂ : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo (x i - r i) (x i + r i) := by
    rw [ProperArc.coe_ofIoo, image_circleTurnPoint_Ioo (k := k) hk₁ (by linarith) (by linarith)]
  have c₂₃ : (ProperArc.ofIoo _ _ h₂₃ : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo (x i + r i) (nextCut x i - r (i + 1)) := by
    rw [ProperArc.coe_ofIoo, image_circleTurnPoint_Ioo (k := k) (by linarith) g (by linarith)]
  have c₃₄ : (ProperArc.ofIoo _ _ h₃₄ : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo (x (i + 1) - r (i + 1)) (x (i + 1) + r (i + 1)) := by
    rw [ProperArc.coe_ofIoo, ← image_circleTurnPoint_Ioo (k := k) (by linarith) (by linarith) hk₂]
    have hnext : nextCut x i = x (i + 1) ∨ nextCut x i = x (i + 1) + 1 := by
      simpa using nextCut_sub_one x (i + 1)
    rcases hnext with he | he
    · rw [he]
    · rw [he, show x (i + 1) + 1 - r (i + 1) = x (i + 1) - r (i + 1) + 1 by ring,
        show x (i + 1) + 1 + r (i + 1) = x (i + 1) + r (i + 1) + 1 by ring,
        ← image_add_const_Ioo, image_image]
      simp only [circleTurnPoint_periodic _]
  -- The conjugate in the cell, and its transporter off the enlarged cell.
  obtain ⟨η, R, hη, hηt, hR, hρη⟩ := hconj _ (ProperArc.isBounded_ofIoo _ _ h₂₃)
  obtain ⟨u, hu, huK⟩ := hηt.exists_unitary_of_bounded _ _ (h₁₂.trans (h₂₃.trans h₃₄))
  have hT := singleCell_transport A hadd (HilbertTensorPow.place i) lam hlam _ _ _ _ h₁₂ h₂₃ h₃₄
    (fun a ha ↦ by
      rw [hπ _ (ProperArc.isBounded_ofIoo _ _ _) ha]
      exact h.core i _ c₂₃.subset a ha)
    (fun a ha v hv ↦ by
      rw [hπ _ (ProperArc.isBounded_ofIoo _ _ _) ha]
      exact h.commute_place_middle hn hx hW i i (.inr rfl) _ c₁₂ a ha v hv)
    (fun a ha v hv ↦ by
      rw [hπ _ (ProperArc.isBounded_ofIoo _ _ _) ha]
      exact h.commute_place_middle hn hx hW (i + 1) i (.inl (by simp)) _ c₃₄ a ha v hv)
    (fun c d hcd hd a ha v ↦ by
      rw [hπ _ (ProperArc.isBounded_ofIoo _ _ _) ha]
      refine h.commute_place hadd hx i _ ?_ a ha v
      rw [ProperArc.coe_ofIoo, image_circleTurnPoint_Ioo hk₁ (by linarith) hk₂,
        disjoint_image_iff OnePoint.coe_injective]
      exact hd)
    η hη u hu huK
  have hTu : HilbertTensorPow.place i (star u) ∈ unitary _ :=
    Unitary.map_mem (HilbertTensorPow.place i) (Unitary.star_mem hu)
  let 𝒜 : Set (H →L[ℂ] H) :=
    ⋃ J : ProperArc, ⋃ _ : J.IsBounded, (A.algebras J : Set (H →L[ℂ] H))
  have h𝒜 {a : H →L[ℂ] H} : a ∈ 𝒜 ↔ ∃ J : ProperArc, J.IsBounded ∧ a ∈ A.algebras J := by
    simp [𝒜]
  refine ⟨_, vacuumFromConjugate_isometry _ hTu S₀ hS₀ R hR,
    h.family.intertwiner_of_line hadd hinner _ fun I hI a ha ↦ ?_⟩
  rw [← hπ I hI ha]
  refine vacuumFromConjugate_intertwiner 𝒜 lam ρ η (localised_mapsTo A hη) _ hTu ?_ S₀ ?_ R ?_ a
    (h𝒜.2 ⟨I, hI, ha⟩)
  · intro b hb
    obtain ⟨J, hJ, hb⟩ := h𝒜.1 hb
    obtain ⟨c, d, hcd, rfl⟩ := hJ.eq_ofIoo
    exact hT c d hcd b hb
  · intro b hb
    obtain ⟨J, hJ, hb⟩ := h𝒜.1 hb
    exact hinter J hJ b hb
  · intro b hb
    obtain ⟨J, hJ, hb⟩ := h𝒜.1 hb
    exact hρη J hJ b hb

/-- A pasted representation along three or more cuts contains the vacuum representation.
`module: reference-vacuum-copy.vacuum_three` -/
theorem IsPasted.exists_vacuum_isometry {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hadd : A.IsStronglyAdditive) (hinner : A.IsInnerContinuous)
    (hrigid : A.HasLocalRigidity) (hspatial : A.HasSpatialArcFamilies)
    (hn : 3 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    (h : A.IsPasted x r W π) :
    ∃ S : H →L[ℂ] HilbertTensorPow H n, S.adjoint ∘L S = 1 ∧
      ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L a := by
  obtain ⟨i, hi⟩ := exists_cell_off_infty hx hn
  exact h.exists_vacuum_isometry_of_cell hadd hinner hrigid hspatial (by omega) hx hW i hi

end CircleNet

end CftAnyons
#print axioms CftAnyons.CircleNet.IsPasted.exists_vacuum_isometry
