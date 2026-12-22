/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CutCode
import CftAnyons.Defs.WindowOperator
import CftAnyons.Results.Nets.MovingVacuum
import CftAnyons.Results.Nets.PastedLocality
import CftAnyons.Results.Nets.PastedRepresentation
import CftAnyons.Results.Nets.RunCollar
import CftAnyons.Results.Nets.WindowLifts
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact local lifts of the local observables to the code of the cuts

An observable of an arc `I` acts on the moving vacuum of a configuration through the pasted
representation. Only the slots of the labels near `I` take part, and only their places matter. So
the observables of `I` lift to operators on the words over a run of bins around `I`, exactly and for
all configurations at once. The run and the stage from which this holds depend on the data of the
moving vacuum and the arcs only. -/

@[expose] public section

open ContinuousLinearMap Filter Set

namespace CftAnyons

open scoped HilbertTensor InnerProduct
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Unitaries in all slots -/

section frames

variable {N : ℕ}

private theorem placeAll_val_mem (u : Fin N → unitary (H →L[ℂ] H)) :
    (placeAll fun l ↦ (u l).val) ∈ unitary (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N) :=
  placeAll_mem_unitary fun l ↦ (u l).2

/-- Conjugation by a product of unitaries keeps the commutation with all operators in one slot. -/
private theorem commute_conj_placeAll {T : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N}
    (u : Fin N → unitary (H →L[ℂ] H)) {l : Fin N} (h : ∀ v : H →L[ℂ] H, Commute T (place l v))
    (v : H →L[ℂ] H) :
    Commute ((placeAll fun l ↦ (u l).val) * T * star (placeAll fun l ↦ (u l).val)) (place l v) := by
  have hv : place l v = (placeAll fun l ↦ (u l).val) * place l (star (u l).val * v * (u l).val) *
      star (placeAll fun l ↦ (u l).val) := by
    have e : (u l).val * star (u l).val = 1 := Unitary.mul_star_self_of_mem (u l).2
    rw [placeAll_mul_place_mul_star (fun l ↦ (u l).2)]
    congr 1
    rw [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
  rw [hv]
  exact (h _).map (Unitary.conjStarAlgAut ℂ _ ⟨_, placeAll_val_mem u⟩)

/-- Products of unitaries that differ only in slots that commute with `T` conjugate `T` to the same
operator. -/
private theorem conj_placeAll_congr {T : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N}
    (u u' : Fin N → unitary (H →L[ℂ] H))
    (h : ∀ l, u l ≠ u' l → ∀ v : H →L[ℂ] H, Commute T (place l v)) :
    (placeAll fun l ↦ (u l).val) * T * star (placeAll fun l ↦ (u l).val) =
      (placeAll fun l ↦ (u' l).val) * T * star (placeAll fun l ↦ (u' l).val) := by
  set U := placeAll fun l ↦ (u l).val
  set U' := placeAll fun l ↦ (u' l).val
  let Z := placeAll fun l ↦ (star (u' l) * u l).val
  have hZ : Commute T Z := commute_placeAll fun l ↦ by
    by_cases hl : u l = u' l
    · simp only [hl, Unitary.star_mul_self, OneMemClass.coe_one, map_one]
      exact Commute.one_right T
    · exact h l hl _
  have hU : U = U' * Z := by
    simp only [U, U', Z, ← placeAll_mul]
    congr 1
    funext l
    exact congrArg Subtype.val (show u l = u' l * (star (u' l) * u l) by
      rw [← mul_assoc, Unitary.mul_star_self, one_mul])
  have hZZ : Z * star Z = 1 :=
    Unitary.mul_star_self_of_mem (placeAll_val_mem fun l ↦ star (u' l) * u l)
  rw [hU, star_mul, mul_assoc U', ← hZ.eq]
  calc U' * (T * Z) * (star Z * star U') = U' * T * (Z * star Z) * star U' := by
        simp only [mul_assoc]
    _ = U' * T * star U' := by rw [hZZ, mul_one]

end frames

/-! ### Places in a run of bins -/

section places

variable {n : ℕ} [NeZero n]

/-- A point lies in one bin only. -/
private theorem cellBin_eq {i i' : ZMod n} {p : OnePoint ℝ} (h : p ∈ cellBin n i)
    (h' : p ∈ cellBin n i') : i = i' := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hsub {i : ZMod n} {s : ℝ} (hs : s ∈ Ico ((i.val : ℝ) / n) (((i.val + 1 : ℕ) : ℝ) / n)) :
      s ∈ Ico (0 : ℝ) (0 + 1) := by
    refine ⟨le_trans (by positivity) hs.1, hs.2.trans_le ?_⟩
    rw [zero_add, div_le_one hn₀]
    exact_mod_cast i.val_lt
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨s', hs', he⟩ := h'
  obtain rfl := circleTurnPoint_injOn_Ico 0 (hsub hs') (hsub hs) he
  have h₁ := (div_le_iff₀ hn₀).1 hs.1
  have h₂ := (lt_div_iff₀ hn₀).1 hs.2
  have h₃ := (div_le_iff₀ hn₀).1 hs'.1
  have h₄ := (lt_div_iff₀ hn₀).1 hs'.2
  have a₁ : i.val < i'.val + 1 := by exact_mod_cast h₁.trans_lt h₄
  have a₂ : i'.val < i.val + 1 := by exact_mod_cast h₃.trans_lt h₂
  exact ZMod.val_injective n (by omega)

/-- A turn over the point of a place lies in the bin of the place. Any lift is allowed. -/
private theorem circleTurnPoint_mem_cellBin {g : ℕ} {p : ZMod n × Fin g} {t : ℝ}
    (ht : (t : UnitAddCircle) = gridPoint p) : circleTurnPoint t ∈ cellBin n p.1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hg : (0 : ℝ) < g := by exact_mod_cast p.2.pos
  rw [gridPoint, ZMod.toAddCircle_apply, ← AddCircle.coe_add] at ht
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
    (show ((t - (p.1.val / n + p.2.val / (n * g)) : ℝ) : UnitAddCircle) = 0 by
      rw [AddCircle.coe_sub, ht, sub_self])
  obtain rfl : t = p.1.val / n + p.2.val / (n * g) + z := by
    rw [zsmul_eq_mul, mul_one] at hz
    linarith
  have hz' (s : ℝ) : circleTurnPoint (s + z) = circleTurnPoint s := by
    simpa using circleTurnPoint_periodic.int_mul z s
  rw [hz']
  have h₁ : (p.2.val : ℝ) / (n * g) < 1 / n := by
    rw [div_lt_div_iff₀ (by positivity) hn, one_mul, mul_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast p.2.isLt) hn
  refine mem_image_of_mem _ ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  push_cast
  rw [add_div]
  linarith

/-- If a turn over the point of a place is on the arc of a run, then the place is in the run. -/
private theorem fst_mem_cyclicArc {g r : ℕ} {j : ZMod n} (hr : 0 < r) (hrn : r < n)
    {p : ZMod n × Fin g} {t : ℝ} (ht : (t : UnitAddCircle) = gridPoint p)
    (h : circleTurnPoint t ∈ cellArc n r j hr hrn) : p.1 ∈ cyclicArc n r j := by
  change _ ∈ (cellArc n r j hr hrn : Set (OnePoint ℝ)) at h
  rw [coe_cellArc_eq_interior] at h
  obtain ⟨i, hi, h'⟩ := mem_iUnion₂.1 (interior_subset h)
  exact cellBin_eq (circleTurnPoint_mem_cellBin ht) h' ▸ hi

/-- The cut after `i`, read on the circle, is the cut `i + 1`, also after the last cut. -/
private theorem coe_nextCut (y : Fin n → ℝ) (i : Fin n) :
    (nextCut y i : UnitAddCircle) = y (i + 1) := by
  unfold nextCut
  split_ifs with h
  · rfl
  · have h₀ : i + 1 = 0 := Fin.ext (by
      rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Fin.val_zero,
        show i.val + 1 = n by omega, Nat.mod_self])
    rw [h₀, AddCircle.coe_add, AddCircle.coe_period, add_zero]

omit [NeZero n] in
/-- Places with the same mask agree at every label that is in the window. -/
private theorem eq_of_placeMask_eq {N g : ℕ} {S : Set (ZMod n)} {x x' : Fin N → ZMod n × Fin g}
    (h : placeMask S x = placeMask S x') {l : Fin N} (hl : (x l).1 ∈ S) : x' l = x l := by
  have := congrFun (congrFun h ⟨_, hl⟩) l
  simp only [placeMask, ite_true] at this
  split_ifs at this with h₁
  exact Prod.ext h₁ (Option.some_injective _ this).symm

end places

namespace MovingVacuumData

variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-! ### The representation of one configuration -/

/-- A configuration that the law allows has real lifts and a pasted representation with the moving
vacuum. Both cuts of a cell are within a quarter of `2⁻ᵏ` turns of every point of the enlarged
cell. -/
private theorem exists_representation (hA : A.IsStronglyAdditive) (k : ℕ)
    {x : Fin (cutCount D.m k) → UnitAddCircle} (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) :
    ∃ (y : Fin (cutCount D.m k) → ℝ) (π : ProperArc → (H →L[ℂ] H) →
        (HilbertTensorPow H (cutCount D.m k) →L[ℂ] HilbertTensorPow H (cutCount D.m k))),
      (∀ i, (y i : UnitAddCircle) = x i) ∧ IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧
      A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π ∧
      A.IsVacuumIntertwiner π (D.movingVacuum k x).toContinuousLinearMap ∧
      ∀ i, ∀ t ∈ ({y i, nextCut y i} : Set ℝ),
        Ioo (y i - cutRadius D.q k) (nextCut y i + cutRadius D.q k) ⊆
          Ioo (t - 2 / (8 * 2 ^ k : ℕ)) (t + 2 / (8 * 2 ^ k : ℕ)) := by
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨y, -, hy, -, -, -, hcuts, -, hgap⟩ := D.exists_lift k hx (x' := x) (fun i ↦ by
    rw [sub_self, norm_zero, cutRadius]; positivity) s hs
  have hq : (1 : ℝ) ≤ D.q := by exact_mod_cast D.q_pos
  -- In units of `u = 2⁻ᵏ`, the radius is at most `1 / 16` and the gap less than `5 / 64`.
  set u : ℝ := (2 ^ k)⁻¹ with hu
  have hu₀ : 0 < u := by positivity
  have hρ : cutRadius D.q k ≤ u / 16 := by
    have : cutRadius D.q k = (D.q : ℝ)⁻¹ * u / 16 := by rw [cutRadius, hu]; field_simp
    linarith [mul_le_of_le_one_left hu₀.le (inv_le_one_of_one_le₀ hq)]
  have hn : 2 / ((8 * 2 ^ k : ℕ) : ℝ) = u / 4 := by
    push_cast; rw [hu]; field_simp; norm_num
  have hgap' (i) : nextCut y i - y i < 5 / 64 * u := by
    have hpu : u * 2 ^ k = 1 := inv_mul_cancel₀ (by positivity)
    calc nextCut y i - y i = u * (2 ^ k * (nextCut y i - y i)) := by rw [← mul_assoc, hpu, one_mul]
      _ < u * (5 / 64) := mul_lt_mul_of_pos_left (hgap i).2 hu₀
      _ = _ := mul_comm _ _
  have hpos (i) : y i < nextCut y i := by
    linarith [hcuts.gap i, hcuts.pos i, hcuts.pos (i + 1)]
  obtain ⟨⟨π, hπ⟩, hJ⟩ := D.isVacuumIntertwiner hA k hx hy hcuts
  refine ⟨y, π, hy, hcuts, hπ, hJ π hπ, fun i t ht ↦ ?_⟩
  rw [hn]
  rcases ht with rfl | rfl <;>
    exact Ioo_subset_Ioo (by linarith [hpos i, hgap' i]) (by linarith [hpos i, hgap' i])

/-! ### The lifts -/

/-- If every turn off the arc of a run is at least two bins away from `I`, then the observables of
`I` lift to operators supported on the run. -/
private theorem exists_lifts_of_run (hA : A.IsStronglyAdditive) {I : ProperArc} {k n : ℕ} [NeZero n]
    (hn : n = 8 * 2 ^ k) {j : ZMod n} {r : ℕ} {hr : 0 < r} {hrn : r < n}
    (hfar : ∀ t : ℝ, circleTurnPoint t ∉ cellArc n r j hr hrn →
      Disjoint (I : Set (OnePoint ℝ)) (circleTurnPoint '' Ioo (t - 2 / n) (t + 2 / n)))
    {g : ℕ} {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
    (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) :
    ∃ Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟, ∀ a,
      IsBinSupportedOn B (cyclicArc n r j : Set (ZMod n)) (Λ a) ∧
      ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
      ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
        cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
          Λ a ∘L (movingFibre D.rotation.onCircle b B x ∘L
            (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap) =
          (movingFibre D.rotation.onCircle b B x ∘L
            (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap) ∘L
              (a : H →L[ℂ] H) := by
  -- The space is not zero, so there is a basis letter.
  have hJ : Nonempty J := by
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    have hΩ : A.vacuum = 0 := (b.hasSum_repr A.vacuum).unique hasSum_empty
    simpa [hΩ] using A.vacuum_norm
  have hN : 2 ≤ cutCount D.m k := by
    have hm : 2 ≤ D.m := Nat.le_of_dvd (NeZero.pos _) D.even.two_dvd
    rw [cutCount_eq]
    exact hm.trans (Nat.le_mul_of_pos_left _ (by positivity))
  let good : Set (Fin (cutCount D.m k) → ZMod n × Fin g) :=
    {x | cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0}
  let S : Set (ZMod n) := cyclicArc n r j
  choose! y π hy hcuts hπ hvac hcell using
    fun (x : Fin (cutCount D.m k) → ZMod n × Fin g) (hx : x ∈ good) ↦
      D.exists_representation hA k hx
  let u (x : Fin (cutCount D.m k) → ZMod n × Fin g) (l : Fin (cutCount D.m k)) :
    unitary (H →L[ℂ] H) := D.rotation.onCircle (-gridPoint (x l))
  let U (x : Fin (cutCount D.m k) → ZMod n × Fin g) := placeAll fun l ↦ (u x l).val
  -- If `I` meets the enlarged cell of `i`, then the places of `i` and `i + 1` are in the run.
  have hmeet {x} (hx : x ∈ good) {i : Fin (cutCount D.m k)}
      (hi : ¬ Disjoint (I : Set (OnePoint ℝ)) (circleTurnPoint ''
        Ioo (y x i - cutRadius D.q k) (nextCut (y x) i + cutRadius D.q k))) :
      (x i).1 ∈ S ∧ (x (i + 1)).1 ∈ S := by
    have key {l} {t : ℝ} (ht : t ∈ ({y x i, nextCut (y x) i} : Set ℝ))
        (hl : (t : UnitAddCircle) = gridPoint (x l)) : (x l).1 ∈ S := by
      refine fst_mem_cyclicArc hr hrn hl (of_not_not fun hC ↦ hi ?_)
      exact (hfar t hC).mono_right (image_mono (hn ▸ hcell x hx i t ht))
    exact ⟨key (Or.inl rfl) (hy x hx i),
      key (Or.inr rfl) ((coe_nextCut (y x) i).trans (hy x hx (i + 1)))⟩
  -- Slots of labels outside the run commute with the representation.
  have hout {x} (hx : x ∈ good) {l} (hl : (x l).1 ∉ S) {a : H →L[ℂ] H} (ha : a ∈ A.algebras I)
      (v : H →L[ℂ] H) : Commute (π x I a) (place l v) :=
    (hπ x hx).commute_place hA (hcuts x hx) l I (of_not_not fun hd ↦ hl (hmeet hx hd).1) a ha v
  -- Two configurations with the same places in the run have the same representation on `I`.
  have hsame {x x'} (hx : x ∈ good) (hx' : x' ∈ good) (hm : placeMask S x = placeMask S x')
      {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) : π x I a = π x' I a := by
    refine ((hπ x hx).eqOn_of_near hA hN (hcuts x hx) (hcuts x' hx') (hπ x' hx') I
      (fun i hi ↦ ?_) ha).symm
    obtain ⟨h₁, h₂⟩ := hmeet hx (not_disjoint_iff_nonempty_inter.2 hi)
    have e₁ := eq_of_placeMask_eq hm h₁
    have e₂ := eq_of_placeMask_eq hm h₂
    refine ⟨⟨?_, rfl, by rw [e₁]⟩, ?_, rfl, by rw [e₂]⟩
    · rw [hy x' hx', hy x hx, e₁]
    · rw [hy x' hx', hy x hx, e₂]
  -- The conjugated representations satisfy the hypotheses of the lifts from a window.
  let P (x : Fin (cutCount D.m k) → ZMod n × Fin g) (a : A.algebras I) :=
    U x * π x I a * star (U x)
  have hnorm (x) (hx : x ∈ good) (a : A.algebras I) : ‖P x a‖ ≤ ‖(a : H →L[ℂ] H)‖ :=
    (((hπ x hx).family.rep I (mem_univ _)).conj ⟨_, placeAll_val_mem (u x)⟩).norm_apply_le rfl a.2
  have hstar (x) (hx : x ∈ good) (a : A.algebras I) : star (P x a) = P x (star a) := by
    change star (U x * π x I a * star (U x)) = U x * π x I (star (a : H →L[ℂ] H)) * star (U x)
    rw [((hπ x hx).family.rep I (mem_univ _)).map_star I rfl a a.2, star_mul, star_mul,
      star_star, mul_assoc]
  have hcomm (x) (hx : x ∈ good) (a : A.algebras I) (l) (hl : (x l).1 ∉ S) (v : H →L[ℂ] H) :
      Commute (P x a) (place l v) := commute_conj_placeAll (u x) (hout hx hl a.2) v
  have hcongr (x) (hx : x ∈ good) (x') (hx' : x' ∈ good) (hm : placeMask S x = placeMask S x')
      (a : A.algebras I) : P x a = P x' a := by
    change U x * π x I a * star (U x) = U x' * π x' I a * star (U x')
    rw [← hsame hx hx' hm a.2]
    refine conj_placeAll_congr (u x) (u x') fun l hl v ↦ hout hx (fun hS ↦ hl ?_) a.2 v
    exact congrArg (fun p ↦ D.rotation.onCircle (-gridPoint p)) (eq_of_placeMask_eq hm hS).symm
  obtain ⟨Λ, hΛ⟩ := exists_window_lifts (X := A.algebras I) S b B
    (ν := fun a ↦ ‖(a : H →L[ℂ] H)‖) (fun a ↦ norm_nonneg _) good hnorm hstar hcomm hcongr
  refine ⟨Λ, fun a ↦ ⟨(hΛ a).1, (hΛ a).2.1, (hΛ a).2.2.1, fun x hx ↦ ?_⟩⟩
  have hU : star (U x) * U x = 1 := Unitary.star_mul_self_of_mem (placeAll_val_mem (u x))
  have hPU : P x a ∘L U x = U x ∘L π x I a := by
    change U x * π x I a * star (U x) * U x = U x * π x I a
    rw [mul_assoc, hU, mul_one]
  let V := (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap
  let ι := (wordFibre b B x).toContinuousLinearMap
  calc (Λ a ∘L ι) ∘L U x ∘L V = ι ∘L (P x a ∘L U x) ∘L V := by rw [(hΛ a).2.2.2 x hx]; rfl
    _ = ι ∘L U x ∘L (π x I a ∘L V) := by rw [hPU]; rfl
    _ = ((ι ∘L U x) ∘L V) ∘L (a : H →L[ℂ] H) := by rw [hvac x hx I a a.2]; rfl

/-- **Exact local lifts.** If `I` is compactly inside `K`, then at every late stage there is a run
of bins with its arc compactly inside `K` such that the observables of `I` lift to operators
supported on the run, with the same bound, compatible with adjoints, and exact on every
configuration in the support of the law of the cuts. The stage and the run depend on the data and
the arcs only, not on the grid, the bases or the observable. `module: cut-code-lifts.exists` -/
theorem exists_cutCode_lifts (hA : A.IsStronglyAdditive) {I K : ProperArc}
    (h : I.CompactlyInside K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {n : ℕ} [NeZero n], n = 8 * 2 ^ k →
      ∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n), (cellArc n r j hr hrn).CompactlyInside K ∧
        ∀ {g : ℕ} {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
          (b : HilbertBasis J ℂ H)
          (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟),
        ∃ Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟, ∀ a,
          IsBinSupportedOn B (cyclicArc n r j : Set (ZMod n)) (Λ a) ∧
          ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
          ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
            cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
              Λ a ∘L (movingFibre D.rotation.onCircle b B x ∘L
                (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap) =
              (movingFibre D.rotation.onCircle b B x ∘L
                (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap) ∘L
                  (a : H →L[ℂ] H) := by
  have hlim : Tendsto (fun k : ℕ ↦ 8 * 2 ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop' (by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hlim.eventually h.eventually_exists_cellArc)
  refine ⟨k₀, fun k hk n _ hnk ↦ ?_⟩
  obtain ⟨j, r, hr, hrn, hrun, hfar⟩ : ∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n),
      (cellArc n r j hr hrn).CompactlyInside K ∧ ∀ t : ℝ, circleTurnPoint t ∉ cellArc n r j hr hrn →
        Disjoint (I : Set (OnePoint ℝ)) (circleTurnPoint '' Ioo (t - 2 / n) (t + 2 / n)) := by
    subst hnk
    exact hk₀ k hk
  exact ⟨j, r, hr, hrn, hrun, fun b B ↦ D.exists_lifts_of_run hA hnk hfar b B⟩

end MovingVacuumData

end CftAnyons
