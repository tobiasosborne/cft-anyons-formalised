/-
Copyright (c) 2026 Tobias J. Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias J. Osborne
-/
module

public import CftAnyons.Defs.Bandwidth
public import CftAnyons.ForMathlib.EuclideanCoordinates
public import CftAnyons.ForMathlib.GramSchmidtPivots
public import Mathlib.Data.Finset.Sort

/-! # Completing an isometry with ordered support windows

Let `S` be an isometry from `N` to `M` sites whose column `j` is supported in `[l j, h j]`, with `l`
and `h` monotone. Gram–Schmidt on the columns of `1 - S * Sᴴ`, in site order, gives the detail
columns. The sites where it returns zero are the slots, and the `j`-th slot lies in `[l j, h j]` by
a rank count on prefixes.
-/

@[expose] public section

open scoped Matrix
open Finset Submodule Module InnerProductSpace EuclideanSpace

namespace CftAnyons.Modes

open CftAnyons.Matrix (BandwidthLE)

variable {M N : ℕ}

/-! ### Coordinate subspaces -/

private noncomputable abbrev sites {n : ℕ} (s : Set (Fin n)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  span ℂ (basisFun (Fin n) ℂ '' s)

/-- If the rows in `s` of an isometry only meet columns in `t`, then a vector whose image is
supported in `s` is supported in `t`. -/
private theorem comap_sites_le {S : Matrix (Fin M) (Fin N) ℂ} (hS : Sᴴ * S = 1)
    {s : Set (Fin M)} {t : Set (Fin N)} (h : ∀ i ∈ s, ∀ j ∉ t, S i j = 0) :
    (sites s).comap S.toEuclideanLin ≤ sites t := by
  intro x hx
  refine mem_span_basisFun_image.mpr fun j hj => ?_
  rw [← Matrix.leftInverse_toEuclideanLin hS x]
  change ∑ i, Sᴴ j i * S.toEuclideanLin x i = 0
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ s
  · simp [h i hi j hj]
  · rw [mem_span_basisFun_image.mp (mem_comap.mp hx) i hi, mul_zero]

/-- If the columns in `t` are supported in `s`, then `S` maps `sites t` into `sites s`. -/
private theorem sites_le_comap {S : Matrix (Fin M) (Fin N) ℂ}
    {s : Set (Fin M)} {t : Set (Fin N)} (h : ∀ i ∉ s, ∀ j ∈ t, S i j = 0) :
    sites t ≤ (sites s).comap S.toEuclideanLin := by
  refine span_le.mpr ?_
  rintro _ ⟨j, hj, rfl⟩
  refine mem_comap.mpr (mem_span_basisFun_image.mpr fun i hi => ?_)
  rw [Matrix.toEuclideanLin_basisFun]
  exact h i hi j hj

/-! ### The detail columns and the slots -/

/-- The projection `1 - S * Sᴴ` onto the complement of the range of an isometry `S`. -/
private noncomputable def defect (S : Matrix (Fin M) (Fin N) ℂ) :
    EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) :=
  (1 - S * Sᴴ).toEuclideanLin

/-- The columns of `1 - S * Sᴴ`. -/
private noncomputable abbrev defectCol (S : Matrix (Fin M) (Fin N) ℂ) (k : Fin M) :
    EuclideanSpace ℂ (Fin M) :=
  defect S (basisFun (Fin M) ℂ k)

/-- The Gram–Schmidt output on the columns of `1 - S * Sᴴ`, zero at dependent columns. -/
private noncomputable abbrev detail (S : Matrix (Fin M) (Fin N) ℂ) :
    Fin M → EuclideanSpace ℂ (Fin M) :=
  gramSchmidtNormed ℂ (defectCol S)

open scoped Classical in
/-- The sites that carry no detail column. -/
private noncomputable def slots (S : Matrix (Fin M) (Fin N) ℂ) : Finset (Fin M) :=
  {k | detail S k = 0}

private theorem mem_slots {S : Matrix (Fin M) (Fin N) ℂ} {k : Fin M} :
    k ∈ slots S ↔ detail S k = 0 := by
  simp [slots]

private theorem detail_mem_span (S : Matrix (Fin M) (Fin N) ℂ) (k : Fin M) :
    detail S k ∈ span ℂ (defectCol S '' Set.Iic k) := by
  rw [← span_gramSchmidt_Iic, ← span_gramSchmidtNormed]
  exact subset_span ⟨k, Set.self_mem_Iic, rfl⟩

private theorem defect_eq (S : Matrix (Fin M) (Fin N) ℂ) :
    defect S = LinearMap.id - S.toEuclideanLin ∘ₗ Sᴴ.toEuclideanLin := by
  simp [defect]

private theorem conjTranspose_detail {S : Matrix (Fin M) (Fin N) ℂ} (hS : Sᴴ * S = 1)
    (k : Fin M) : Sᴴ.toEuclideanLin (detail S k) = 0 := by
  refine (span_le.mpr ?_ : _ ≤ Sᴴ.toEuclideanLin.ker) (detail_mem_span S k)
  rintro _ ⟨i, -, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, defectCol, defect_eq, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, map_sub]
  rw [Matrix.leftInverse_toEuclideanLin hS, sub_self]

private theorem defect_detail {S : Matrix (Fin M) (Fin N) ℂ} (hS : Sᴴ * S = 1) (k : Fin M) :
    defect S (detail S k) = detail S k := by
  rw [defect_eq, LinearMap.sub_apply, LinearMap.comp_apply, conjTranspose_detail hS, map_zero,
    LinearMap.id_apply, sub_zero]

private theorem ker_defect {S : Matrix (Fin M) (Fin N) ℂ} (hS : Sᴴ * S = 1) :
    (defect S).ker = S.toEuclideanLin.range := by
  ext x
  rw [LinearMap.mem_ker, defect_eq, LinearMap.sub_apply, sub_eq_zero]
  refine ⟨fun h => ⟨_, h.symm⟩, ?_⟩
  rintro ⟨y, rfl⟩
  rw [LinearMap.comp_apply, Matrix.leftInverse_toEuclideanLin hS, LinearMap.id_apply]

/-! ### Counting slots -/

/-- Rank–nullity for `1 - S * Sᴴ` on the vectors supported in `s`. The hypothesis holds for
prefixes. -/
private theorem card_filter_slots {S : Matrix (Fin M) (Fin N) ℂ} (hS : Sᴴ * S = 1)
    (s : Finset (Fin M)) (hs : span ℂ (detail S '' s) = span ℂ (defectCol S '' s)) :
    #{k ∈ s | k ∈ slots S} = finrank ℂ ((sites (s : Set (Fin M))).comap S.toEuclideanLin) := by
  classical
  have hrank := ((defect S).domRestrict (sites (s : Set (Fin M)))).finrank_range_add_finrank_ker
  have hrange : ((defect S).domRestrict (sites (s : Set (Fin M)))).range =
      span ℂ (defectCol S '' s) := by
    rw [LinearMap.range_domRestrict, map_span, Set.image_image]
  have hker : finrank ℂ ((defect S).domRestrict (sites (s : Set (Fin M)))).ker =
      finrank ℂ ((sites (s : Set (Fin M))).comap S.toEuclideanLin) := by
    rw [LinearMap.ker_domRestrict, ker_defect hS, ← finrank_map_subtype_eq, map_comap_subtype,
      inf_comm, ← map_comap_eq]
    exact (equivMapOfInjective _ (Matrix.leftInverse_toEuclideanLin hS).injective _).finrank_eq.symm
  rw [hrange, ← hs, finrank_span_gramSchmidtNormed_image, hker, finrank_span_basisFun_image,
    ← card_filter_add_card_filter_not (s := s) (· ∈ slots S), add_comm] at hrank
  simp only [mem_slots] at hrank ⊢
  exact (Nat.add_right_cancel hrank).symm

private theorem card_slots {S : Matrix (Fin M) (Fin N) ℂ} (hS : Sᴴ * S = 1) :
    #(slots S) = N := by
  have h := card_filter_slots hS univ (by
    rw [coe_univ, Set.image_univ, Set.image_univ, span_gramSchmidtNormed_range, span_gramSchmidt])
  have htop : sites ((univ : Finset (Fin M)) : Set (Fin M)) = ⊤ := by
    rw [sites, coe_univ, Set.image_univ, ← OrthonormalBasis.coe_toBasis, Basis.span_eq]
  rw [htop, comap_top, finrank_top, finrank_euclideanSpace_fin] at h
  simpa using h

private theorem card_filter_Iio_orderEmbOfFin {A : Finset (Fin M)} (hA : #A = N) (j : Fin N) :
    #{k ∈ Iio (A.orderEmbOfFin hA j) | k ∈ A} = j := by
  rw [← Fin.card_Iio j, ← card_map (A.orderEmbOfFin hA).toEmbedding]
  congr 1
  ext k
  constructor
  · intro hk
    obtain ⟨hk, hkA⟩ := mem_filter.mp hk
    obtain ⟨u, rfl⟩ := (A.range_orderEmbOfFin hA).ge hkA
    exact mem_map_of_mem _ (mem_Iio.mpr ((A.orderEmbOfFin hA).lt_iff_lt.mp (mem_Iio.mp hk)))
  · intro hk
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hk
    exact mem_filter.mpr ⟨mem_Iio.mpr ((A.orderEmbOfFin hA).lt_iff_lt.mpr (mem_Iio.mp hu)),
      A.orderEmbOfFin_mem hA u⟩

private theorem card_filter_Iic_orderEmbOfFin {A : Finset (Fin M)} (hA : #A = N) (j : Fin N) :
    #{k ∈ Iic (A.orderEmbOfFin hA j) | k ∈ A} = j + 1 := by
  rw [← insert_Iio, filter_insert, ite_eq_left (A.orderEmbOfFin_mem hA j),
    card_insert_of_notMem (by simp), card_filter_Iio_orderEmbOfFin]

/-- Slot `j` is not to the left of window `j`. -/
private theorem le_slot {S : Matrix (Fin M) (Fin N) ℂ} (hS : Sᴴ * S = 1) {l : Fin N → ℤ}
    (hl : Monotone l) (hsupp : ∀ i j, S i j ≠ 0 → l j ≤ (i : ℤ)) (j : Fin N) :
    l j ≤ ((slots S).orderEmbOfFin (card_slots hS) j : ℤ) := by
  set b := (slots S).orderEmbOfFin (card_slots hS)
  by_contra! hbad
  have hle : (sites (Iic (b j) : Set (Fin M))).comap S.toEuclideanLin ≤
      sites (Iio j : Finset (Fin N)) := by
    refine comap_sites_le hS fun i hi u hu => ?_
    by_contra hne
    have h₁ := hsupp i u hne
    have h₂ : l j ≤ l u := hl (by simpa using hu)
    have h₃ : (i : ℤ) ≤ b j := by simpa using hi
    omega
  have hcard := finrank_mono hle
  rw [← card_filter_slots hS _ (by rw [coe_Iic, span_gramSchmidtNormed, span_gramSchmidt_Iic]),
    card_filter_Iic_orderEmbOfFin, finrank_span_basisFun_image, Fin.card_Iio] at hcard
  omega

/-- Slot `j` is not to the right of window `j`. -/
private theorem slot_le {S : Matrix (Fin M) (Fin N) ℂ} (hS : Sᴴ * S = 1) {h : Fin N → ℤ}
    (hh : Monotone h) (hsupp : ∀ i j, S i j ≠ 0 → (i : ℤ) ≤ h j) (j : Fin N) :
    ((slots S).orderEmbOfFin (card_slots hS) j : ℤ) ≤ h j := by
  set b := (slots S).orderEmbOfFin (card_slots hS)
  by_contra! hbad
  have hle : sites (Iic j : Finset (Fin N)) ≤
      (sites (Iio (b j) : Finset (Fin M))).comap S.toEuclideanLin := by
    refine sites_le_comap fun i hi u hu => ?_
    by_contra hne
    have h₁ := hsupp i u hne
    have h₂ : h u ≤ h j := hh (by simpa using hu)
    have h₃ : (b j : ℤ) ≤ i := by simpa using hi
    omega
  have hcard := finrank_mono hle
  rw [← card_filter_slots hS _ (by rw [coe_Iio, span_gramSchmidtNormed, span_gramSchmidt_Iio]),
    card_filter_Iio_orderEmbOfFin, finrank_span_basisFun_image, Fin.card_Iic] at hcard
  omega

/-! ### Support of the detail columns -/

private theorem detail_apply_of_lt {S : Matrix (Fin M) (Fin N) ℂ} (hS : Sᴴ * S = 1)
    {i k : Fin M} (hik : i < k) : detail S k i = 0 := by
  have hself : (defect S).adjoint = defect S := by
    rw [defect, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp [Matrix.conjTranspose_mul]
  calc detail S k i = inner ℂ (basisFun (Fin M) ℂ i) (detail S k) := by
        simp [basisFun_apply, inner_single_left]
    _ = inner ℂ (defectCol S i) (detail S k) := by
        rw [← LinearMap.adjoint_inner_right, hself, defect_detail hS]
    _ = 0 := by
        rw [← inner_conj_symm]
        simp [gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℂ _ hik]

private theorem exists_window_of_detail_apply_ne_zero {S : Matrix (Fin M) (Fin N) ℂ}
    {l h : Fin N → ℤ} (hsupp : ∀ i j, S i j ≠ 0 → l j ≤ (i : ℤ) ∧ (i : ℤ) ≤ h j)
    {i k : Fin M} (hki : k < i) (hne : detail S k i ≠ 0) :
    ∃ j, l j ≤ (k : ℤ) ∧ (i : ℤ) ≤ h j := by
  by_contra! hnone
  have hle : span ℂ (defectCol S '' Set.Iic k) ≤ sites {i}ᶜ := by
    refine span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    refine mem_span_basisFun_image.mpr fun t ht => ?_
    obtain rfl : t = i := by simpa using ht
    have hu : u ≤ k := hu
    rw [defectCol, defect, Matrix.toEuclideanLin_basisFun]
    change (1 - S * Sᴴ : Matrix (Fin M) (Fin M) ℂ) t u = 0
    rw [Matrix.sub_apply, Matrix.one_apply_ne (hu.trans_lt hki).ne', zero_sub, neg_eq_zero,
      Matrix.mul_apply]
    refine sum_eq_zero fun j _ => ?_
    by_contra hprod
    have h₁ := (hsupp t j (left_ne_zero_of_mul hprod)).2
    have h₂ := (hsupp u j (star_ne_zero.mp (right_ne_zero_of_mul hprod))).1
    have h₃ : (u : ℤ) ≤ k := by exact_mod_cast hu
    exact (hnone j (h₂.trans h₃)).not_ge h₁
  exact hne (mem_span_basisFun_image.mp (hle (detail_mem_span S k)) i (by simp))

/-! ### Assembly -/

/-- Two mutually orthogonal orthonormal families on complementary index sets combine. -/
private theorem orthonormal_extend {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : κ → ι} (hb : Function.Injective b) {g : κ → E} {v : ι → E} (hg : Orthonormal ℂ g)
    (hv : Orthonormal ℂ fun i : {i // i ∉ Set.range b} => v i)
    (hgv : ∀ j, ∀ i ∉ Set.range b, inner ℂ (g j) (v i) = 0) :
    Orthonormal ℂ (Function.extend b g v) := by
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · by_cases hi : i ∈ Set.range b
    · obtain ⟨j, rfl⟩ := hi
      rw [hb.extend_apply, hg.norm_eq_one]
    · rw [Function.extend_apply' _ _ _ hi]
      exact hv.norm_eq_one ⟨i, hi⟩
  · change inner ℂ (Function.extend b g v i) (Function.extend b g v k) = 0
    by_cases hi : i ∈ Set.range b <;> by_cases hk : k ∈ Set.range b
    · obtain ⟨j, rfl⟩ := hi
      obtain ⟨u, rfl⟩ := hk
      rw [hb.extend_apply, hb.extend_apply]
      exact hg.inner_eq_zero fun h => hik (congrArg b h)
    · obtain ⟨j, rfl⟩ := hi
      rw [hb.extend_apply, Function.extend_apply' _ _ _ hk, hgv j k hk]
    · obtain ⟨u, rfl⟩ := hk
      rw [hb.extend_apply, Function.extend_apply' _ _ _ hi, ← inner_conj_symm, hgv u i hi,
        map_zero]
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hk]
      exact hv.inner_eq_zero (i := ⟨i, hi⟩) (j := ⟨k, hk⟩) fun h => hik (congrArg Subtype.val h)

/-- The columns of `S` at the slots and the detail columns elsewhere are orthonormal. -/
private theorem orthonormal_completion {S : Matrix (Fin M) (Fin N) ℂ} (hS : Sᴴ * S = 1)
    {b : Fin N → Fin M} (hb : Function.Injective b) (hrange : Set.range b = slots S) :
    Orthonormal ℂ (Function.extend b (fun j => WithLp.toLp 2 (S.col j)) (detail S)) := by
  refine orthonormal_extend hb (Matrix.orthonormal_col_iff.mpr hS) ?_ fun j i _ => ?_
  · exact (gramSchmidtNormed_orthonormal' (defectCol S)).comp
      (fun i : {i // i ∉ Set.range b} => ⟨i, fun h => i.2 (hrange.ge (mem_slots.mpr h))⟩)
      fun i k h => Subtype.ext (Subtype.mk.inj h)
  · rw [← Matrix.toEuclideanLin_basisFun, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_detail hS, inner_zero_right]

/-- The support conditions on the columns of a completion bound its bandwidth by the width of the
windows. -/
private theorem bandwidthLE_of_windows {S : Matrix (Fin M) (Fin N) ℂ}
    {U : Matrix (Fin M) (Fin M) ℂ} {b : Fin N → Fin M} {l h : Fin N → ℤ} {w : ℕ}
    (hsupp : ∀ i j, S i j ≠ 0 → l j ≤ (i : ℤ) ∧ (i : ℤ) ≤ h j) (hw : ∀ j, h j - l j ≤ (w : ℤ))
    (hU : ∀ i j, U i (b j) = S i j) (hslot : ∀ j, l j ≤ (b j : ℤ) ∧ (b j : ℤ) ≤ h j)
    (hdetail : ∀ k, k ∉ Set.range b → ∀ i, U i k ≠ 0 →
      k ≤ i ∧ ((i : ℤ) ≤ (k : ℤ) ∨ ∃ j, l j ≤ (k : ℤ) ∧ (i : ℤ) ≤ h j)) :
    BandwidthLE U w := by
  intro i k hd
  contrapose! hd
  by_cases hk : k ∈ Set.range b
  · obtain ⟨j, rfl⟩ := hk
    have h₁ := hsupp i j (hU i j ▸ hd)
    have h₂ := hslot j
    have h₃ := hw j
    exact abs_le.mpr (by constructor <;> omega)
  · obtain ⟨hki, hi⟩ := hdetail k hk i hd
    have hki : (k : ℤ) ≤ i := by exact_mod_cast hki
    rw [abs_of_nonneg (sub_nonneg.mpr hki)]
    obtain hi | ⟨j, hj, hi⟩ := hi
    · omega
    · have := hw j
      omega

/-- An isometry with ordered support windows admits a unitary completion at ordered slots.
`module: anchored-completion.ordered` -/
theorem exists_unitary_completion_ordered (S : Matrix (Fin M) (Fin N) ℂ)
    (hS : Sᴴ * S = 1) (l h : Fin N → ℤ) (hl : Monotone l) (hh : Monotone h)
    (hsupp : ∀ i j, S i j ≠ 0 → l j ≤ (i : ℤ) ∧ (i : ℤ) ≤ h j)
    (w : ℕ) (hw : ∀ j, h j - l j ≤ (w : ℤ)) :
    ∃ U ∈ Matrix.unitaryGroup (Fin M) ℂ, ∃ b : Fin N ↪o Fin M,
      (∀ i j, U i (b j) = S i j) ∧ (∀ j, l j ≤ (b j : ℤ) ∧ (b j : ℤ) ≤ h j) ∧
      (∀ k, k ∉ Set.range b → ∀ i, U i k ≠ 0 →
        k ≤ i ∧ ((i : ℤ) ≤ (k : ℤ) ∨ ∃ j, l j ≤ (k : ℤ) ∧ (i : ℤ) ≤ h j)) ∧
      BandwidthLE U w := by
  let b := (slots S).orderEmbOfFin (card_slots hS)
  let col : Fin M → EuclideanSpace ℂ (Fin M) :=
    Function.extend b (fun j => WithLp.toLp 2 (S.col j)) (detail S)
  let U : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i k => col k i
  have hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ := Matrix.mem_unitaryGroup_iff_orthonormal_col.mpr
    (orthonormal_completion hS b.injective ((slots S).range_orderEmbOfFin _))
  have hagree (i j) : U i (b j) = S i j :=
    congrArg (fun x : EuclideanSpace ℂ (Fin M) => x i) (b.injective.extend_apply _ _ j)
  have hslot (j) : l j ≤ (b j : ℤ) ∧ (b j : ℤ) ≤ h j :=
    ⟨le_slot hS hl (fun i j hij => (hsupp i j hij).1) j,
      slot_le hS hh (fun i j hij => (hsupp i j hij).2) j⟩
  have hdetail (k) (hk : k ∉ Set.range b) (i) (hi : U i k ≠ 0) :
      k ≤ i ∧ ((i : ℤ) ≤ (k : ℤ) ∨ ∃ j, l j ≤ (k : ℤ) ∧ (i : ℤ) ≤ h j) := by
    have hne : detail S k i ≠ 0 := by
      rwa [← show col k = detail S k from Function.extend_apply' _ _ _ hk]
    have hki : k ≤ i := le_of_not_gt fun hik => hne (detail_apply_of_lt hS hik)
    refine ⟨hki, hki.eq_or_lt.imp (fun heq => by rw [heq]) fun hlt => ?_⟩
    exact exists_window_of_detail_apply_ne_zero hsupp hlt hne
  exact ⟨U, hU, b, hagree, hslot, hdetail, bandwidthLE_of_windows hsupp hw hagree hslot hdetail⟩

/-- An isometry with nondecreasing anchors admits an ordered unitary completion of twice the
input radius. `module: anchored-completion.anchored` -/
theorem exists_unitary_completion_anchored (S : Matrix (Fin M) (Fin N) ℂ)
    (hS : Sᴴ * S = 1) (a : Fin N → ℤ) (ha : Monotone a) (r : ℕ)
    (hsupp : ∀ i j, S i j ≠ 0 → |(i : ℤ) - a j| ≤ (r : ℤ)) :
    ∃ U ∈ Matrix.unitaryGroup (Fin M) ℂ, ∃ b : Fin N ↪o Fin M,
      (∀ i j, U i (b j) = S i j) ∧ (∀ j, |(b j : ℤ) - a j| ≤ (r : ℤ)) ∧
      (∀ k, k ∉ Set.range b → ∀ i, U i k ≠ 0 →
        k ≤ i ∧ (i : ℤ) ≤ (k : ℤ) + 2 * (r : ℤ)) ∧ BandwidthLE U (2 * r) := by
  obtain ⟨U, hU, b, hagree, hslot, hdetail, hband⟩ :=
    exists_unitary_completion_ordered S hS (fun j => a j - r) (fun j => a j + r)
      (fun _ _ hij => sub_le_sub_right (ha hij) _) (fun _ _ hij => add_le_add_left (ha hij) _)
      (fun i j hij => by
        have := abs_le.mp (hsupp i j hij)
        constructor <;> omega)
      (2 * r) (fun j => by push_cast; omega)
  refine ⟨U, hU, b, hagree, fun j => ?_, fun k hk i hi => ?_, hband⟩
  · have := hslot j
    exact abs_le.mpr (by constructor <;> omega)
  · obtain ⟨hki, hle | ⟨j, hj, hij⟩⟩ := hdetail k hk i hi <;> exact ⟨hki, by omega⟩

end CftAnyons.Modes
