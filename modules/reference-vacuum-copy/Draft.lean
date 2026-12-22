/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
import CftAnyons

/-! # Draft of `reference-vacuum-copy`

Not part of the library. Check it from `lean/` with
`scripts/lake.sh env lean ../modules/reference-vacuum-copy/Draft.lean`. -/

open Set
open scoped OnePoint

namespace CftAnyons

open scoped HilbertTensor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Proposed definition -/

/-- Every locally normal representation of the algebra of one arc on the space of the net is
unitarily equivalent to the identity representation. -/
def CircleNet.HasSpatialArcRepresentations (A : CircleNet H) : Prop :=
  ∀ (I : ProperArc) (π : (H →L[ℂ] H) → (H →L[ℂ] H)), A.IsLocallyNormalRep {I} π →
    ∃ V ∈ unitary (H →L[ℂ] H), ∀ a ∈ A.algebras I, π a = V * a * star V

theorem trivialCircleNet_hasSpatialArcRepresentations :
    trivialCircleNet.HasSpatialArcRepresentations := by
  intro I π hπ
  refine ⟨1, one_mem _, fun a ha ↦ ?_⟩
  have hs : a = (a 1) • (1 : ℂ →L[ℂ] ℂ) := by ext; simp
  rw [one_mul, star_one, mul_one, hs, hπ.map_smul I rfl _ _ (one_mem _), hπ.map_one]

/-- The derived rule on any space that is isometric to the space of the net. -/
theorem CircleNet.HasSpatialArcRepresentations.exists_equiv {A : CircleNet H}
    (hA : A.HasSpatialArcRepresentations) (e : H ≃ₗᵢ[ℂ] K) (I : ProperArc)
    {π : (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalRep {I} π) :
    ∃ V : H ≃ₗᵢ[ℂ] K, ∀ a ∈ A.algebras I,
      π a = (V : H →L[ℂ] K) ∘L a ∘L (V.symm : K →L[ℂ] H) := by
  obtain ⟨u, hu, hq⟩ := hA I _ (hπ.starAlgHom_comp (StarAlgHom.ofClass e.symm.conjStarAlgEquiv)
    ((IsNormalOn.id univ).comp_clm (e.symm : K →L[ℂ] H) (e : H →L[ℂ] K)))
  let U := Unitary.linearIsometryEquiv ⟨u, hu⟩
  have hU (x : H) : U.symm x = star u x := rfl
  have hU' (x : H) : U x = u x := rfl
  refine ⟨U.trans e, fun a ha ↦ ?_⟩
  have h : e.symm.conjStarAlgEquiv (π a) = u * a * star u := hq a ha
  ext x
  have hx := congrArg (fun T : H →L[ℂ] H ↦ e (T (e.symm x))) h
  simpa [hU, hU'] using hx

/-! ### The tensor powers of a space that is isometric to its tensor square -/

open HilbertTensorPow HilbertTensor in
/-- One transition identifies every nonempty tensor power with the space itself. -/
theorem HilbertTensorPow.exists_equiv_of_square (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    ∀ n : ℕ, Nonempty (HilbertTensorPow H (n + 1) ≃ₗᵢ[ℂ] H)
  | 0 => ⟨(exists_equivOne (E := H)).choose⟩
  | n + 1 => by
    obtain ⟨e⟩ := HilbertTensorPow.exists_equiv_of_square W n
    let f : (Fin (n + 2) → H) → H ⊗̂ H :=
      fun x ↦ tmul (e (ptmul (x ∘ Fin.castSucc))) (x (Fin.last _))
    obtain ⟨V, hV⟩ := exists_linearIsometry_of_inner_eq ptmul f dense_span_ptmul
      (by intro x y; simp [f, inner_ptmul, Fin.prod_univ_castSucc])
    have hsurj : Function.Surjective V := by
      let R : Submodule ℂ (H ⊗̂ H) := LinearMap.range V.toLinearMap
      have hR : IsClosed (R : Set (H ⊗̂ H)) := V.isometry.isClosedEmbedding.isClosed_range
      have hall (v : HilbertTensorPow H (n + 1)) (y : H) : tmul (e v) y ∈ R := by
        let B : HilbertTensorPow H (n + 1) →L[ℂ] H ⊗̂ H :=
          (tmul.flip y).comp (e : HilbertTensorPow H (n + 1) →L[ℂ] H)
        have hB : IsClosed ((R.comap B.toLinearMap : Submodule ℂ _) :
            Set (HilbertTensorPow H (n + 1))) := hR.preimage B.continuous
        refine closure_minimal (Submodule.span_le.mpr ?_) hB (dense_span_ptmul v)
        rintro _ ⟨w, rfl⟩
        refine ⟨ptmul (Fin.snoc w y : Fin (n + 2) → H), (hV _).trans ?_⟩
        have h₁ : (Fin.snoc w y : Fin (n + 2) → H) ∘ Fin.castSucc = w := by
          funext k; simp
        simp only [f, h₁, Fin.snoc_last]
        rfl
      intro v
      refine closure_minimal (Submodule.span_le.mpr ?_) hR (dense_span_tmul v)
      rintro _ ⟨v, w, rfl⟩
      simpa using hall (e.symm v) w
    exact ⟨(LinearIsometryEquiv.ofSurjective V hsurj).trans W.symm⟩

/-! ### Turns and the real chart -/

/-- The chart point of a turn `t` with `|t - k| < 1 / 2` for the integer `k`. -/
theorem circleTurnPoint_eq_tan {k : ℤ} {t : ℝ} (h₁ : k - 1 / 2 < t) (h₂ : t < k + 1 / 2) :
    circleTurnPoint t = ((Real.tan (Real.pi * (t - k)) : ℝ) : OnePoint ℝ) := by
  have hper : circleTurnPoint t = circleTurnPoint (t - k) := by
    simpa using circleTurnPoint_periodic.int_mul k (t - k)
  rw [hper]
  apply netCayley.injective
  apply Subtype.ext
  set s := t - k with hs
  have hc : 0 < Real.cos (Real.pi * s) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  rw [netCayley_coe, circleTurnPoint, Homeomorph.apply_symm_apply, Circle.coe_exp]
  have hexp : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) =
      (Real.cos (Real.pi * s) + Real.sin (Real.pi * s) * Complex.I) ^ 2 := by
    rw [show ((2 * Real.pi * s : ℝ) * Complex.I : ℂ) =
      (Real.pi * s : ℝ) * Complex.I + (Real.pi * s : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, sq]
  rw [hexp, Real.tan_eq_sin_div_cos]
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * s)
  generalize Real.cos (Real.pi * s) = c at *
  generalize Real.sin (Real.pi * s) = d at *
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hsq' : (d : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  have hnum : (1 : ℂ) - (d / c : ℝ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.sub_re, Complex.re_ofReal_mul] at this
    simp at this
  rw [eq_div_iff hnum]
  push_cast
  field_simp
  linear_combination (c + d * Complex.I) * (hsq' - (d : ℂ) ^ 2 * Complex.I_sq)

theorem tan_turn_lt {k : ℤ} {s t : ℝ} (hs : k - 1 / 2 < s) (hst : s < t)
    (ht : t < k + 1 / 2) : Real.tan (Real.pi * (s - k)) < Real.tan (Real.pi * (t - k)) := by
  apply Real.strictMonoOn_tan
  · constructor <;> nlinarith [Real.pi_pos]
  · constructor <;> nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- An interval of turns that stays away from infinity is an interval of the chart. -/
theorem image_circleTurnPoint_Ioo {k : ℤ} {s t : ℝ} (hs : k - 1 / 2 < s) (hst : s < t)
    (ht : t < k + 1 / 2) :
    circleTurnPoint '' Ioo s t =
      ((↑) : ℝ → OnePoint ℝ) '' Ioo (Real.tan (Real.pi * (s - k))) (Real.tan (Real.pi * (t - k))) := by
  have hπ := Real.pi_pos
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    rw [circleTurnPoint_eq_tan (hs.trans hu.1) (hu.2.trans ht)]
    exact mem_image_of_mem _ ⟨tan_turn_lt hs hu.1 (hu.2.trans ht),
      tan_turn_lt (hs.trans hu.1) hu.2 ht⟩
  · rintro _ ⟨y, hy, rfl⟩
    let v := k + Real.arctan y / Real.pi
    have hv₁ : k - 1 / 2 < v := by
      have := (lt_div_iff₀ hπ).2 (by linarith [Real.neg_pi_div_two_lt_arctan y] :
        (-(1 / 2)) * Real.pi < Real.arctan y)
      simp only [v]; linarith
    have hv₂ : v < k + 1 / 2 := by
      have := (div_lt_iff₀ hπ).2 (by linarith [Real.arctan_lt_pi_div_two y] :
        Real.arctan y < (1 / 2) * Real.pi)
      simp only [v]; linarith
    have hv : Real.tan (Real.pi * (v - k)) = y := by
      rw [show Real.pi * (v - k) = Real.arctan y by simp only [v]; field_simp; ring,
        Real.tan_arctan]
    refine ⟨v, ⟨?_, ?_⟩, by rw [circleTurnPoint_eq_tan hv₁ hv₂]; exact congrArg _ hv⟩
    · by_contra! h
      rcases h.eq_or_lt with h | h
      · exact hy.1.ne (by rw [← hv, h])
      · linarith [hy.1, tan_turn_lt hv₁ h (hst.trans ht)]
    · by_contra! h
      rcases h.eq_or_lt with h | h
      · exact hy.2.ne (by rw [← hv, h])
      · linarith [hy.2, tan_turn_lt (hs.trans hst) h hv₂]

/-- The turns that give infinity are the half-integers. -/
theorem circleTurnPoint_half (k : ℤ) : circleTurnPoint (k + 1 / 2) = ∞ := by
  have hper : circleTurnPoint (k + 1 / 2) = circleTurnPoint (1 / 2) := by
    simpa [add_comm] using circleTurnPoint_periodic.int_mul k (1 / 2)
  rw [hper]
  apply netCayley.injective
  rw [circleTurnPoint, Homeomorph.apply_symm_apply, netCayley_infty]
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  exact Subtype.ext (by simp)

theorem exists_int_of_infty_notMem {s t : ℝ} (hst : s ≤ t)
    (h : ∞ ∉ circleTurnPoint '' Icc s t) : ∃ k : ℤ, k - 1 / 2 < s ∧ t < k + 1 / 2 := by
  have h₀ := Int.floor_le (s + 1 / 2)
  have h₁ := Int.lt_floor_add_one (s + 1 / 2)
  refine ⟨⌊s + 1 / 2⌋, lt_of_le_of_ne (by linarith) fun he ↦ h ?_, ?_⟩
  · refine ⟨s, ⟨le_rfl, hst⟩, ?_⟩
    rw [← he, ← circleTurnPoint_half (⌊s + 1 / 2⌋ - 1)]
    congr 1
    push_cast
    ring
  · by_contra! ht
    exact h ⟨_, ⟨by linarith, ht⟩, circleTurnPoint_half ⌊s + 1 / 2⌋⟩

/-! ### A cell away from infinity -/

/-- With at least three cuts, infinity lies off the closed enlarged cell of some `i`. -/
theorem IsCircleCuts.exists_cell_off_infty {n : ℕ} [NeZero n] {x r : Fin n → ℝ}
    (hx : IsCircleCuts x r) (hn : 3 ≤ n) :
    ∃ i, ∞ ∉ circleTurnPoint '' Icc (x i - r i) (nextCut x i + r (i + 1)) := by
  by_contra! hall
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have ha : a = 0 := Fin.ext (by simp [a])
  have hab : a + 1 = b := Fin.ext (by rw [Fin.val_add_one_of_lt' (by simp [a]; omega)])
  have hbc : b + 1 = c := Fin.ext (by rw [Fin.val_add_one_of_lt' (by simp [b]; omega)])
  have hl : l + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Fin.val_zero,
      show l.val + 1 = n by simp only [l]; omega, Nat.mod_self]
  have hna : nextCut x a = x b := by
    rw [nextCut, ite_eq_left (by simp [a]; omega), hab]
  have hnb : nextCut x b = x c := by
    rw [nextCut, ite_eq_left (by simp [b]; omega), hbc]
  have hnl : nextCut x l = x 0 + 1 := by
    rw [nextCut, ite_eq_right (by simp only [l]; omega)]
  obtain ⟨t, ht, ht'⟩ := hall a
  obtain ⟨t', hs, hs'⟩ := hall b
  obtain ⟨w, hw, hw'⟩ := hall l
  rw [hna, hab] at ht
  rw [hnb, hbc] at hs
  rw [hnl, hl] at hw
  have gab := hx.gap a
  have gbc := hx.gap b
  rw [hna, hab] at gab
  rw [hnb, hbc] at gbc
  have hcl : x c - r c ≤ x l - r l := by
    rcases (show c ≤ l from Fin.mk_le_mk.2 (by omega)).eq_or_lt with h | h
    · rw [h]
    · linarith [hx.core_le h, hx.gap c, hx.pos c]
  have gl := hx.gap l
  rw [hnl, hl] at gl
  have gc := hx.gap c
  have gc' := hx.core_le_turn c
  have pa := hx.pos a
  have pb := hx.pos b
  have pc := hx.pos c
  have pl := hx.pos l
  rw [ha] at *
  have he : t = t' := circleTurnPoint_injOn_Ico (x 0 - r 0)
    ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ (ht'.trans hs'.symm)
  subst he
  obtain ⟨m, hm⟩ := exists_int_of_circleTurnPoint_eq (hw'.trans ht'.symm)
  have h₁ : (0 : ℝ) < m := by linarith [hw.1, ht.2]
  have h₂ : (m : ℝ) < 1 := by linarith [hw.2, hs.1]
  have h₁' : (0 : ℤ) < m := by exact_mod_cast h₁
  have h₂' : m < (1 : ℤ) := by exact_mod_cast h₂
  omega

/-! ### The vacuum copy -/

namespace CircleNet

variable {A : CircleNet H}

/-- The value of a transportable endomorphism on a bounded arc is a unitary conjugate, by one
unitary for the arc. This is the hypothesis `huK` of `singleCell_transport`. -/
theorem IsTransportable.exists_unitary_of_bounded {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (h : A.IsTransportable ρ) (a b : ℝ) (hab : a < b) :
    ∃ u ∈ unitary (H →L[ℂ] H), ∀ T ∈ A.algebras (ProperArc.ofIoo a b hab),
      u * ρ T * star u = T := by
  have hL : b + 1 < b + 2 := by linarith
  obtain ⟨ρ', u, hρ', hu, hi⟩ := h (.ofIoo (b + 1) (b + 2) hL) (ProperArc.isBounded_ofIoo _ _ _)
  refine ⟨u, hu, fun T hT ↦ ?_⟩
  have hd : Disjoint (ProperArc.ofIoo a b hab : Set (OnePoint ℝ))
      (ProperArc.ofIoo (b + 1) (b + 2) hL) := by
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo,
      disjoint_image_iff OnePoint.coe_injective, Set.disjoint_left]
    exact fun y hy hy' ↦ by linarith [hy.2, hy'.1]
  rw [hi _ (ProperArc.isBounded_ofIoo a b hab) T hT,
    hρ'.localised _ (ProperArc.isBounded_ofIoo a b hab) hd T hT, mul_assoc,
    Unitary.mul_star_self_of_mem hu, mul_one]

/-- The criterion for sectors holds for the line restriction of every locally normal family on the
whole circle, on a space that is isometric to the space of the net. -/
theorem IsLocallyNormalFamily.criterion (hA : A.HasSpatialArcRepresentations) (e : H ≃ₗᵢ[ℂ] K)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (h : A.IsLocallyNormalFamily univ π)
    {lam : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hlam : ∀ I : ProperArc, I.IsBounded → EqOn lam (π I) (A.algebras I)) (I : ProperArc) :
    ∃ V : H ≃ₗᵢ[ℂ] K, ∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I →
      ∀ a ∈ A.algebras J, lam a = (V : H →L[ℂ] K) ∘L a ∘L (V.symm : K →L[ℂ] H) := by
  obtain ⟨V, hV⟩ := hA.exists_equiv e I.compl (h.rep I.compl (mem_univ _))
  refine ⟨V, fun J hJ hd a ha ↦ ?_⟩
  have hle := ProperArc.le_compl_of_disjoint hd
  rw [hlam J hJ ha, h.compatible J (mem_univ _) _ (mem_univ _) hle a ha,
    hV a (A.algebras.monotone hle ha)]

/-- **Target**, for a cell away from infinity. -/
theorem IsPasted.exists_vacuum_isometry_of_cell {n : ℕ} [NeZero n] {x r : Fin n → ℝ}
    {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hadd : A.IsStronglyAdditive) (hinner : A.IsInnerContinuous)
    (hrigid : A.HasLocalRigidity) (hspatial : A.HasSpatialArcRepresentations)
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
  have h₁₂ : Real.tan (Real.pi * ((x i - r i) - k)) < Real.tan (Real.pi * ((x i + r i) - k)) :=
    tan_turn_lt hk₁ (by linarith) (by linarith)
  have h₂₃ : Real.tan (Real.pi * ((x i + r i) - k)) < Real.tan (Real.pi * ((nextCut x i - r (i + 1)) - k)) :=
    tan_turn_lt (by linarith) g (by linarith)
  have h₃₄ : Real.tan (Real.pi * ((nextCut x i - r (i + 1)) - k)) < Real.tan (Real.pi * ((nextCut x i + r (i + 1)) - k)) :=
    tan_turn_lt (by linarith) (by linarith) hk₂
  have c₁₂ : (ProperArc.ofIoo _ _ h₁₂ : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo (x i - r i) (x i + r i) := by
    rw [ProperArc.coe_ofIoo, image_circleTurnPoint_Ioo (k := k) hk₁ (by linarith) (by linarith)]
  have c₂₃ : (ProperArc.ofIoo _ _ h₂₃ : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo (x i + r i) (nextCut x i - r (i + 1)) := by
    rw [ProperArc.coe_ofIoo, image_circleTurnPoint_Ioo (k := k) (by linarith) g (by linarith)]
  have c₃₄ : (ProperArc.ofIoo _ _ h₃₄ : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo (x (i + 1) - r (i + 1)) (x (i + 1) + r (i + 1)) := by
    rw [ProperArc.coe_ofIoo, ← image_circleTurnPoint_Ioo (k := k) (by linarith) (by linarith) hk₂]
    rcases nextCut_eq_or x i with he | he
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

/-- **Target** for at least three cuts. -/
theorem IsPasted.exists_vacuum_isometry {n : ℕ} [NeZero n] {x r : Fin n → ℝ}
    {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hadd : A.IsStronglyAdditive) (hinner : A.IsInnerContinuous)
    (hrigid : A.HasLocalRigidity) (hspatial : A.HasSpatialArcRepresentations)
    (hn : 3 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    (h : A.IsPasted x r W π) :
    ∃ S : H →L[ℂ] HilbertTensorPow H n, S.adjoint ∘L S = 1 ∧
      ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L a := by
  obtain ⟨i, hi⟩ := hx.exists_cell_off_infty hn
  exact h.exists_vacuum_isometry_of_cell hadd hinner hrigid hspatial (by omega) hx hW i hi

end CircleNet

/-- The trivial net satisfies all hypotheses of the target together. -/
example {n : ℕ} [NeZero n] (hn : 3 ≤ n) {x r : Fin n → ℝ} (hx : IsCircleCuts x r)
    (W : Fin n → ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ) {π} (h : trivialCircleNet.IsPasted x r W π) :
    ∃ S : ℂ →L[ℂ] HilbertTensorPow ℂ n, S.adjoint ∘L S = 1 ∧
      ∀ I : ProperArc, ∀ a ∈ trivialCircleNet.algebras I, π I a ∘L S = S ∘L a :=
  h.exists_vacuum_isometry trivialCircleNet_isStronglyAdditive trivialCircleNet_isInnerContinuous
    trivialCircleNet_hasLocalRigidity trivialCircleNet_hasSpatialArcRepresentations hn hx
    fun _ ↦ trivialCircleNet_isTwoCopyTransition _ _ _ _ _

end CftAnyons

#print axioms CftAnyons.CircleNet.IsPasted.exists_vacuum_isometry
