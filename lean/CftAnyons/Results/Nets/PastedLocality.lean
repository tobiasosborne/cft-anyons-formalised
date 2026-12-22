/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PastedRepresentation
public import CftAnyons.Defs.TensorSlots
public import CftAnyons.Defs.VacuumIntertwiner
public import Mathlib.Topology.Instances.AddCircle.Real
import CftAnyons.Defs.ShortArc
import CftAnyons.Defs.TensorPlaceAll
import CftAnyons.Results.Nets.ArcGeneration
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Pasted representations are local in the cuts and covariant under rotations

A pasted representation depends only on the classes of its cuts on the circle, and a rotation of the
net carries it to one at the rotated cuts, together with its vacuum intertwiners. For a strongly
additive net its value on an arc depends only on the cuts next to that arc. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {n : ℕ} [NeZero n]

/-! ### Real lifts of cuts on the circle -/

private theorem add_one_eq_zero {i : Fin n} (h : ¬i.val + 1 < n) : i + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Fin.val_zero,
    show i.val + 1 = n by omega, Nat.mod_self]

/-- The difference of the next cuts is the difference of the cuts `i + 1`. -/
private theorem nextCut_sub_nextCut (x x' : Fin n → ℝ) (i : Fin n) :
    nextCut x' i - nextCut x i = x' (i + 1) - x (i + 1) := by
  unfold nextCut
  split_ifs with h
  · rfl
  · rw [add_one_eq_zero h]; ring

/-- Circle cuts are in cyclic order. -/
private theorem lt_nextCut {x r : Fin n → ℝ} (hx : IsCircleCuts x r) (i : Fin n) :
    x i < nextCut x i := by
  linarith [hx.gap i, hx.pos i, hx.pos (i + 1)]

/-- The gaps of cuts in cyclic order add up to one turn. -/
private theorem sum_nextCut_sub (x : Fin n → ℝ) : ∑ i, (nextCut x i - x i) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have h₁ (j : Fin m) : nextCut x j.castSucc = x j.succ := by
    rw [nextCut, ite_eq_left (by simp)]
    exact congrArg x (Fin.ext (Fin.val_add_one_of_lt' (by simp)))
  have h₂ : nextCut x (Fin.last m) = x 0 + 1 := by rw [nextCut, ite_eq_right (by simp)]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc (fun i ↦ nextCut x i), Fin.sum_univ_succ x, h₂]
  simp only [h₁]
  ring

/-- With at least two cuts every gap is shorter than one turn. -/
private theorem nextCut_sub_lt_one (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, x i < nextCut x i)
    (i : Fin n) : nextCut x i - x i < 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  rw [← sum_nextCut_sub x]
  exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (sub_pos.2 (hx j))
    fun k _ _ ↦ (sub_pos.2 (hx k)).le

private theorem exists_int_of_coe_eq {s t : ℝ} (h : (s : UnitAddCircle) = t) :
    ∃ c : ℤ, s = t + c := by
  obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h.symm)
  exact ⟨c, by rw [zsmul_eq_mul, mul_one] at hc; linarith⟩

/-- Integer shifts of two neighbouring cuts are equal. -/
private theorem shift_eq (hn : 2 ≤ n) {x x' : Fin n → ℝ} (hx : ∀ i, x i < nextCut x i)
    (hx' : ∀ i, x' i < nextCut x' i) {i : Fin n} {c d : ℤ} (hc : x' i = x i + c)
    (hd : x' (i + 1) = x (i + 1) + d) : d = c := by
  have h := nextCut_sub_nextCut x x' i
  have h₁ := nextCut_sub_lt_one hn hx i
  have h₂ := nextCut_sub_lt_one hn hx' i
  have h₃ : (d : ℝ) - c < 1 := by linarith [hx i]
  have h₄ : (c : ℝ) - d < 1 := by linarith [hx' i]
  have h₃ : d - c < 1 := by exact_mod_cast h₃
  have h₄ : c - d < 1 := by exact_mod_cast h₄
  omega

/-- Two real lifts, in cyclic order, of the same cuts on the circle differ by one integer.
`module: pasted-locality.shift` -/
theorem exists_int_shift {x x' : Fin n → ℝ} (hx : ∀ i, x i < nextCut x i)
    (hx' : ∀ i, x' i < nextCut x' i) (h : ∀ i, (x' i : UnitAddCircle) = x i) :
    ∃ c : ℤ, ∀ i, x' i = x i + c := by
  choose c hc using fun i ↦ exists_int_of_coe_eq (h i)
  have key (k : ℕ) (hk : k < n) : c ⟨k, hk⟩ = c 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have he : (⟨k, by omega⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := Fin.ext (Fin.val_add_one_of_lt' hk)
      rw [← ih (by omega), ← he]
      exact shift_eq (by omega) hx hx' (hc _) (hc _)
  exact ⟨c 0, fun i ↦ by rw [hc i, key i i.2]⟩

/-- An interval of turns and its translate by an integer have the same points. -/
private theorem image_Ioo_add_int {a b a' b' : ℝ} (c : ℤ) (ha : a' = a + c) (hb : b' = b + c) :
    circleTurnPoint '' Ioo a' b' = circleTurnPoint '' Ioo a b := by
  rw [ha, hb, ← image_add_const_Ioo, image_image]
  exact image_congr fun t _ ↦ by simpa using circleTurnPoint_periodic.int_mul c t

namespace CircleNet.IsPasted

/-- A pasted representation does not depend on the real lifts of the cuts.
`module: pasted-locality.lift` -/
theorem of_lift {x x' r : Fin n → ℝ} {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hx : ∀ i, x i < nextCut x i)
    (hx' : ∀ i, x' i < nextCut x' i) (h : ∀ i, (x' i : UnitAddCircle) = x i)
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hπ : A.IsPasted x r W π) : A.IsPasted x' r W π := by
  obtain ⟨c, hc⟩ := exists_int_shift hx hx' h
  refine ⟨hπ.family, fun i I hI ↦ hπ.core i I (hI.trans (image_Ioo_add_int c ?_ ?_).subset),
    fun i hi I hI ↦ hπ.middle i hi I (hI.trans (image_Ioo_add_int c ?_ ?_).subset)⟩
  · rw [hc]; ring
  · linarith [nextCut_sub_nextCut x x' i, hc (i + 1)]
  · rw [hc]; ring
  · rw [hc]; ring

end CircleNet.IsPasted

/-! ### Rotations -/

omit [NeZero n] in
/-- The tensor power of a unitary conjugates an operator on two copies by the tensor square. -/
private theorem map_mul_placePair_mul_star {R : H →L[ℂ] H} (hR : R ∈ unitary (H →L[ℂ] H))
    {i j : Fin n} (h : i ≠ j) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    map n R * placePair i j h T * star (map n R) =
      placePair i j h (HilbertTensor.map R R * T * star (HilbertTensor.map R R)) := by
  let U : unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) := ⟨map n R, map_mem_unitary hR⟩
  let Q : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
    ⟨HilbertTensor.map R R, HilbertTensor.map_mem_unitary hR hR⟩
  let cU := Unitary.conjStarAlgAut ℂ (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) U
  let cQ := Unitary.conjStarAlgAut ℂ (H ⊗̂ H →L[ℂ] H ⊗̂ H) Q
  have hpl (k : Fin n) (a : H →L[ℂ] H) : cU (place k a) = place k (R * a * star R) :=
    placeAll_mul_place_mul_star (fun _ : Fin n ↦ hR) k a
  have hQ (a b : H →L[ℂ] H) :
      cQ (HilbertTensor.map a b) = HilbertTensor.map (R * a * star R) (R * b * star R) := by
    change HilbertTensor.map R R * _ * star (HilbertTensor.map R R) = _
    rw [HilbertTensor.star_map]
    exact HilbertTensor.ext_tmul fun x y ↦ by simp [mul_apply_eq_comp]
  -- Conjugation back on the target of the right side has the values of the placement.
  have key := eq_placePair i j h
    (φ := (cU.symm.toStarAlgHom.comp (placePair i j h)).comp cQ.toStarAlgHom) fun a b ↦ by
      change cU.symm (placePair i j h (cQ (HilbertTensor.map a b))) = _
      rw [hQ, placePair_map, ← hpl, ← hpl, ← _root_.map_mul cU, StarAlgEquiv.symm_apply_apply]
  have hT : cU.symm (placePair i j h (cQ T)) = placePair i j h T := DFunLike.congr_fun key T
  exact (StarAlgEquiv.symm_apply_eq cU).1 hT |>.symm

/-- A locally normal representation after a normal star homomorphism that takes one local algebra
into another. -/
private theorem isLocallyNormalRep_comp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {I I' : ProperArc} {σ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (h : A.IsLocallyNormalRep {I'} σ) (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hφ : IsNormalOn (A.algebras I : Set (H →L[ℂ] H)) φ)
    (hI : ∀ a ∈ A.algebras I, φ a ∈ A.algebras I') :
    A.IsLocallyNormalRep {I} fun a ↦ σ (φ a) := by
  refine ⟨by rw [_root_.map_one, h.map_one], ?_, ?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
  · intro a ha b hb
    rw [_root_.map_add, h.map_add _ rfl _ (hI a ha) _ (hI b hb)]
  · intro z a ha
    rw [_root_.map_smul, h.map_smul _ rfl z _ (hI a ha)]
  · intro a ha b hb
    rw [_root_.map_mul, h.map_mul _ rfl _ (hI a ha) _ (hI b hb)]
  · intro a ha
    rw [StarHomClass.map_star φ, h.map_star _ rfl _ (hI a ha)]
  · exact (h.normal _ rfl).comp hφ fun r ↦
      ⟨r, fun X hX hr ↦ ⟨hI X hX, (NonUnitalStarAlgHom.norm_apply_le φ X).trans hr⟩⟩

/-- Rotating an arc back by `u` turns moves the turns of its points back by `u`. -/
private theorem rot_smul_subset {I : ProperArc} {u a b a' b' : ℝ} (ha : a' = a + u)
    (hb : b' = b + u) (h : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo a' b') :
    ((mobiusRot (2 * Real.pi * -u) • I : ProperArc) : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo a b := by
  rw [coe_mobius_smul_arc]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨t, ht, rfl⟩ := h hp
  exact ⟨t + -u, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    (mobiusRot_smul_circleTurnPoint _ _).symm⟩

namespace CircleNet.IsPasted

/-- A rotation carries a pasted representation at the cuts `x i` to one at the cuts `x i + u`, and
its vacuum intertwiners to vacuum intertwiners. `module: pasted-locality.rotate` -/
theorem rotate {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
    {x r : Fin n → ℝ} {W W' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (u : ℝ)
    (hW : ∀ i ξ, W' i ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (W i ξ)) :
    ∃ π' : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n),
      A.IsPasted (fun i ↦ x i + u) r W' π' ∧
      (∀ I a, π' I a = HilbertTensorPow.map n (R u : H →L[ℂ] H) *
        π (mobiusRot (2 * Real.pi * -u) • I) (star (R u : H →L[ℂ] H) * a * R u) *
          star (HilbertTensorPow.map n (R u : H →L[ℂ] H))) ∧
      ∀ J : H →L[ℂ] HilbertTensorPow H n, A.IsVacuumIntertwiner π J →
        A.IsVacuumIntertwiner π' (HilbertTensorPow.map n (R u : H →L[ℂ] H) ∘L J ∘L
          star (R u : H →L[ℂ] H)) := by
  let U : unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
    ⟨map n (R u : H →L[ℂ] H), map_mem_unitary (R u).2⟩
  have hU : star U.val * U.val = 1 := Unitary.star_mul_self_of_mem U.2
  have hu : star (R u).val * (R u).val = 1 := Unitary.star_mul_self_of_mem (R u).2
  have hu' : (R u).val * star (R u).val = 1 := Unitary.mul_star_self_of_mem (R u).2
  have hinv : R (-u) = star (R u) := by
    rw [Unitary.star_eq_inv, eq_inv_iff_mul_eq_one, ← hR.map_add, neg_add_cancel, hR.map_zero]
  let φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (star (R u))).toStarAlgHom
  have hφ (a : H →L[ℂ] H) : φ a = star (R u).val * a * (R u).val :=
    Unitary.conjStarAlgAut_star_apply (S := ℂ) (R u) a
  have hback (a : H →L[ℂ] H) : (R u).val * φ a * star (R u).val = a := by
    rw [hφ, mul_assoc, mul_assoc, hu', mul_one, ← mul_assoc, hu', one_mul]
  have hmem (I : ProperArc) (a) (ha : a ∈ A.algebras I) :
      φ a ∈ A.algebras (mobiusRot (2 * Real.pi * -u) • I) :=
    (hR.covariant (-u) I).subset ⟨a, ha, by rw [hinv]; rfl⟩
  have hnext (i : Fin n) : nextCut (fun i ↦ x i + u) i = nextCut x i + u := by
    linarith [nextCut_sub_nextCut x (fun i ↦ x i + u) i]
  have hfam : A.IsLocallyNormalFamily univ
      fun I a ↦ π (mobiusRot (2 * Real.pi * -u) • I) (φ a) := by
    refine ⟨fun I _ ↦ isLocallyNormalRep_comp (h.family.rep _ (mem_univ _)) φ ?_ (hmem I),
      fun I _ J _ hIJ a ha ↦ h.family.compatible _ (mem_univ _) _ (mem_univ _) ?_ _ (hmem I a ha)⟩
    · exact (IsNormalOn.id _).mul (star (R u)).val (star (star (R u)).val)
    · change (_ : Set (OnePoint ℝ)) ⊆ _
      rw [coe_mobius_smul_arc, coe_mobius_smul_arc]
      exact image_mono hIJ
  refine ⟨fun I a ↦ U.val * π (mobiusRot (2 * Real.pi * -u) • I) (φ a) * star U.val,
    ⟨hfam.conj U, fun i I hI a ha ↦ ?_, fun i hi I hI a ha ↦ ?_⟩, fun I a ↦ by simp only [hφ]; rfl,
    fun J hJ I a ha ↦ ?_⟩
  · rw [h.core i _ (rot_smul_subset (by ring) (by rw [hnext]; ring) hI) _ (hmem I a ha)]
    exact (placeAll_mul_place_mul_star (fun _ : Fin n ↦ (R u).2) i (φ a)).trans
      (congrArg _ (hback a))
  · rw [h.middle i hi _ (rot_smul_subset (by ring) (by ring) hI) _ (hmem I a ha)]
    refine (map_mul_placePair_mul_star (R u).2 hi _).trans (congrArg _ ?_)
    -- Both sides agree on the vectors `W' i (R u ξ)`.
    ext z
    obtain ⟨η, rfl⟩ := (W' i).surjective z
    obtain ⟨ξ, rfl⟩ : ∃ ξ, (R u).val ξ = η := ⟨star (R u).val η, DFunLike.congr_fun hu' η⟩
    have hQ : star (HilbertTensor.map (R u).val (R u).val) * HilbertTensor.map (R u).val (R u).val =
      1 := Unitary.star_mul_self_of_mem (HilbertTensor.map_mem_unitary (R u).2 (R u).2)
    have hφξ : (R u).val (φ a ξ) = a ((R u).val ξ) := by
      have := DFunLike.congr_fun (congrArg (· * (R u).val) (hback a)) ξ
      rwa [mul_assoc, hu, mul_one] at this
    simp only [mul_apply_eq_comp, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
    rw [hW, show star (HilbertTensor.map (R u).val (R u).val) (HilbertTensor.map (R u).val
      (R u).val (W i ξ)) = W i ξ from DFunLike.congr_fun hQ _, LinearIsometryEquiv.symm_apply_apply,
      ← hW, hφξ]
  · have hJ' := hJ _ _ (hmem I a ha)
    ext η
    change U.val (π _ (φ a) (star U.val (U.val (J (star (R u).val η))))) =
      U.val (J (star (R u).val (a η)))
    rw [show star U.val (U.val (J (star (R u).val η))) = _ from DFunLike.congr_fun hU _]
    refine congrArg U.val ((DFunLike.congr_fun hJ' (star (R u).val η)).trans (congrArg J ?_))
    change φ a (star (R u).val η) = _
    rw [hφ]
    exact congrArg (fun ζ ↦ star (R u).val (a ζ)) (DFunLike.congr_fun hu' η)

end CircleNet.IsPasted

/-! ### Locality in the cuts -/

/-- An arc that misses the ends of all middles lies in a core or in a middle. -/
private theorem exists_core_or_middle (hn : 2 ≤ n) {x r : Fin n → ℝ} (hx : IsCircleCuts x r)
    {I : ProperArc} (hm : ∀ i, circleTurnPoint (x i - r i) ∉ I)
    (hp : ∀ i, circleTurnPoint (x i + r i) ∉ I) :
    ∃ i, (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i + r i) (nextCut x i - r (i + 1)) ∨
      (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - r i) (x i + r i) := by
  have hend (i : Fin n) : circleTurnPoint (nextCut x i - r (i + 1)) ∉ I := by
    have h := nextCut_sub_one x (i + 1)
    rw [add_sub_cancel_right] at h
    rcases h with h | h <;> rw [h]
    · exact hm (i + 1)
    · rw [add_sub_right_comm, circleTurnPoint_periodic]
      exact hm (i + 1)
  obtain ⟨p, hpI⟩ := I.isConnected.nonempty
  obtain ⟨t₀, rfl⟩ := circleTurnPoint_surjective p
  obtain ⟨t, ht, he⟩ := circleTurnPoint_periodic.exists_mem_Ico zero_lt_one t₀ (x 0 - r 0)
  rw [he] at hpI
  -- The last middle that begins before `t`.
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i ↦ x i - r i ≤ t)
    (fun i : Fin n ↦ i.val) ⟨0, by simpa using ht.1⟩
  have hi : x i - r i ≤ t := by simpa using hi
  have hlt : t < nextCut x i - r (i + 1) := by
    by_cases h : i.val + 1 < n
    · rw [nextCut, ite_eq_left h]
      by_contra hge
      have := hmax (i + 1) (by simpa using not_lt.mp hge)
      rw [Fin.val_add_one_of_lt' h] at this
      omega
    · rw [nextCut, ite_eq_right h, add_one_eq_zero h]
      linarith [ht.2]
  have hr := hx.pos i
  refine ⟨i, ?_⟩
  rcases lt_trichotomy t (x i + r i) with h | rfl | h
  · exact Or.inr (ProperArc.le_ofTurnIoo_of_mem (by linarith) (by linarith [hx.small i]) (hm i)
      (hp i) ⟨lt_of_le_of_ne hi (by rintro rfl; exact hm i hpI), h⟩ hpI)
  · exact absurd hpI (hp i)
  · have hlen := nextCut_sub_lt_one hn (lt_nextCut hx) i
    exact Or.inl (ProperArc.le_ofTurnIoo_of_mem (hx.gap i)
      (by linarith [hx.pos (i + 1)]) (hp i) (hend i) ⟨h, hlt⟩ hpI)

namespace CircleNet.IsPasted

/-- Two pasted representations of a strongly additive net agree on an arc if their data agree at the
two cuts of every cell that the arc meets, where a cell is taken with the middles of both its cuts.
Nothing is assumed about the other cuts. `module: pasted-locality.agree` -/
theorem eqOn_of_near (hA : A.IsStronglyAdditive) (hn : 2 ≤ n)
    {x x' r r' : Fin n → ℝ} (hx : IsCircleCuts x r) (hx' : IsCircleCuts x' r')
    {W W' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π π' : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (h' : A.IsPasted x' r' W' π') (I : ProperArc)
    (hI : ∀ i, ((I : Set (OnePoint ℝ)) ∩
        circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1))).Nonempty →
      ((x' i : UnitAddCircle) = x i ∧ r' i = r i ∧ W' i = W i) ∧
        (x' (i + 1) : UnitAddCircle) = x (i + 1) ∧ r' (i + 1) = r (i + 1) ∧
          W' (i + 1) = W (i + 1)) :
    EqOn (π' I) (π I) (A.algebras I) := by
  have hne (i : Fin n) : i - 1 ≠ i := fun hi ↦ by
    have h₁ := congrArg Fin.val (sub_eq_self.1 hi)
    rw [Fin.coe_ofNat_eq_mod, Fin.val_zero, Nat.mod_eq_of_lt hn] at h₁
    exact one_ne_zero h₁
  -- The arc meets cell `i` with its two middles if a subarc lies in a part of it.
  have hnear {I₀ : ProperArc} (hI₀ : I₀ ≤ I) {i : Fin n} {a b : ℝ} (ha : x i - r i ≤ a)
      (hb : b ≤ nextCut x i + r (i + 1))
      (hs : (I₀ : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo a b) :
      ((I : Set (OnePoint ℝ)) ∩
        circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1))).Nonempty := by
    obtain ⟨p, hp⟩ := I₀.isConnected.nonempty
    exact ⟨p, hI₀ hp, image_mono (Ioo_subset_Ioo ha hb) (hs hp)⟩
  refine hA.eqOn_of_finite I (F := range (fun i ↦ circleTurnPoint (x i - r i)) ∪
    range fun i ↦ circleTurnPoint (x i + r i)) ((finite_range _).union (finite_range _))
    (h'.family.rep I (mem_univ _)) (h.family.rep I (mem_univ _)) fun I₀ hI₀ hF a ha ↦ ?_
  rw [disjoint_union_right] at hF
  rw [← h'.family.compatible I₀ (mem_univ _) I (mem_univ _) hI₀ a ha,
    ← h.family.compatible I₀ (mem_univ _) I (mem_univ _) hI₀ a ha]
  obtain ⟨i, hc | hm⟩ := exists_core_or_middle hn hx (I := I₀)
    (fun i hi ↦ disjoint_left.1 hF.1 hi ⟨i, rfl⟩) (fun i hi ↦ disjoint_left.1 hF.2 hi ⟨i, rfl⟩)
  · obtain ⟨⟨hxi, hri, -⟩, hxi', hri', -⟩ := hI i (hnear hI₀
      (by linarith [hx.pos i]) (by linarith [hx.pos (i + 1)]) hc)
    obtain ⟨c, hc₁⟩ := exists_int_of_coe_eq hxi
    obtain ⟨d, hd⟩ := exists_int_of_coe_eq hxi'
    obtain rfl := shift_eq hn (lt_nextCut hx) (lt_nextCut hx') hc₁ hd
    rw [h.core i I₀ hc a ha, h'.core i I₀ (hc.trans (image_Ioo_add_int d ?_ ?_).superset) a ha]
    · rw [hc₁, hri]; ring
    · rw [hri']; linarith [nextCut_sub_nextCut x x' i]
  · obtain ⟨⟨hxi, hri, hWi⟩, -⟩ := hI i (hnear hI₀ le_rfl
      (by linarith [hx.gap i, hx.pos (i + 1)]) hm)
    obtain ⟨c, hc⟩ := exists_int_of_coe_eq hxi
    rw [h.middle i (hne i) I₀ hm a ha,
      h'.middle i (hne i) I₀ (hm.trans (image_Ioo_add_int c ?_ ?_).superset) a ha, hWi]
    · rw [hc, hri]; ring
    · rw [hc, hri]; ring

end CircleNet.IsPasted

end CftAnyons
