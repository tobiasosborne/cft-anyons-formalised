/-
Copyright (c) 2026 Tobias J. Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias J. Osborne
-/
module

public import CftAnyons.Results.Modes.AnchoredCompletion
public import CftAnyons.ForMathlib.OrthogonalSubmoduleCut

/-! # Two block-diagonal layers for a banded unitary

Cut the line at the multiples of `2 * R`. A unitary `U` of bandwidth `R` maps the prefix at a cut
to a space between the prefixes `R` sites shorter and `R` sites longer. So a rotation inside the
window of `2 * R` sites about each cut takes the image of the prefix back to the prefix. These
rotations form `B`, and `C = B * U` preserves the prefix at every cut.
-/

@[expose] public section

open scoped Matrix
open Submodule Module EuclideanSpace

namespace CftAnyons.Modes

open CftAnyons.Matrix (BandwidthLE)

variable {M N : ℕ}

/-! ### Coordinate subspaces -/

private noncomputable abbrev sites (s : Set (Fin M)) : Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
  span ℂ (basisFun (Fin M) ℂ '' s)

private theorem basisFun_mem_sites {s : Set (Fin M)} {i : Fin M} (hi : i ∈ s) :
    basisFun (Fin M) ℂ i ∈ sites s :=
  subset_span ⟨i, hi, rfl⟩

private theorem basisFun_mem_sites_orthogonal {s : Set (Fin M)} {i : Fin M} (hi : i ∉ s) :
    basisFun (Fin M) ℂ i ∈ (sites s)ᗮ :=
  span_basisFun_image_le_orthogonal (Set.disjoint_singleton_left.mpr hi)
    (basisFun_mem_sites (Set.mem_singleton i))

private theorem sites_mono {s t : Set (Fin M)} (hst : s ⊆ t) : sites s ≤ sites t :=
  span_mono (Set.image_mono hst)

private theorem sites_sup (s t : Set (Fin M)) : sites s ⊔ sites t = sites (s ∪ t) := by
  rw [sites, sites, sites, Set.image_union, span_union]

/-! ### Cells and windows -/

/-- The cell `[2 * R * m, 2 * R * (m + 1))` that contains a site. -/
private abbrev cell (R : ℕ) (i : Fin M) : ℕ := i.val / (2 * R)

/-- The window `[2 * R * m - R, 2 * R * m + R)` that contains a site. -/
private abbrev window (R : ℕ) (i : Fin M) : ℕ := (i.val + R) / (2 * R)

private theorem cell_lt_iff {R : ℕ} (hR : 1 ≤ R) {i : Fin M} {m : ℕ} :
    cell R i < m ↔ i.val < m * (2 * R) :=
  Nat.div_lt_iff_lt_mul (by omega)

private theorem window_lt_iff {R : ℕ} (hR : 1 ≤ R) {i : Fin M} {m : ℕ} :
    window R i < m ↔ i.val + R < m * (2 * R) :=
  Nat.div_lt_iff_lt_mul (by omega)

private theorem window_le_iff {R : ℕ} (hR : 1 ≤ R) {i : Fin M} {m : ℕ} :
    window R i ≤ m ↔ i.val < m * (2 * R) + R := by
  rw [← Nat.lt_succ_iff, window_lt_iff hR, Nat.succ_mul]
  omega

private theorem cell_lt_of_window_lt {R : ℕ} (hR : 1 ≤ R) {i : Fin M} {m : ℕ}
    (h : window R i < m) : cell R i < m := by
  rw [window_lt_iff hR] at h
  rw [cell_lt_iff hR]
  omega

private theorem window_le_of_cell_lt {R : ℕ} (hR : 1 ≤ R) {i : Fin M} {m : ℕ}
    (h : cell R i < m) : window R i ≤ m := by
  rw [cell_lt_iff hR] at h
  rw [window_le_iff hR]
  omega

/-! ### The image of a prefix under a banded unitary -/

/-- The image under `U` of the vectors supported below the cut `2 * R * m`. -/
private noncomputable abbrev cutImage (U : Matrix (Fin M) (Fin M) ℂ) (R m : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
  (sites {i | cell R i < m}).map U.toEuclideanLin

private theorem sites_le_cutImage {U : Matrix (Fin M) (Fin M) ℂ} (hU : U * Uᴴ = 1) {R : ℕ}
    (hR : 1 ≤ R) (hband : BandwidthLE U R) (m : ℕ) :
    sites {i | window R i < m} ≤ cutImage U R m := by
  refine span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  refine Submodule.mem_map.mpr
    ⟨Uᴴ.toEuclideanLin (basisFun (Fin M) ℂ i), ?_, Matrix.leftInverse_toEuclideanLin hU _⟩
  refine mem_span_basisFun_image.mpr fun j hj => ?_
  have hi := (window_lt_iff hR).mp hi
  have hj := not_lt.mp (mt (cell_lt_iff hR).mpr hj)
  rw [Matrix.toEuclideanLin_basisFun]
  change star (U i j) = 0
  rw [hband i j (lt_abs.mpr (Or.inr (by omega))), star_zero]

private theorem cutImage_le_sites {U : Matrix (Fin M) (Fin M) ℂ} {R : ℕ} (hR : 1 ≤ R)
    (hband : BandwidthLE U R) (m : ℕ) : cutImage U R m ≤ sites {i | window R i ≤ m} := by
  refine map_le_iff_le_comap.mpr (span_le.mpr ?_)
  rintro _ ⟨j, hj, rfl⟩
  refine mem_comap.mpr (mem_span_basisFun_image.mpr fun i hi => ?_)
  have hj := (cell_lt_iff hR).mp hj
  have hi := not_lt.mp (mt (window_le_iff hR).mpr hi)
  rw [Matrix.toEuclideanLin_basisFun]
  exact hband i j (lt_abs.mpr (Or.inl (by omega)))

private theorem toEuclideanLin_basisFun_mem_cutImage_orthogonal {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : Uᴴ * U = 1) {R m : ℕ} {j : Fin M} (hj : ¬cell R j < m) :
    U.toEuclideanLin (basisFun (Fin M) ℂ j) ∈ (cutImage U R m)ᗮ := by
  refine (mem_orthogonal _ _).mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Matrix.inner_toEuclideanLin_toEuclideanLin hU]
  exact (mem_orthogonal _ _).mp
    (basisFun_mem_sites_orthogonal (s := {i | cell R i < m}) hj) x hx

/-! ### The rotated frame -/

/-- Inside window `m` there is an orthonormal family, indexed by the sites of the window, that takes
the sites below the cut into `cutImage U R m` and the others into its orthogonal complement. -/
private theorem exists_window_frame {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) {R : ℕ} (hR : 1 ≤ R) (hband : BandwidthLE U R)
    (m : ℕ) : ∃ v : Fin M → EuclideanSpace ℂ (Fin M),
      (∀ i, v i ∈ sites {k | window R k = m}) ∧
      (∀ i j, window R i = m → window R j = m → inner ℂ (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, window R i = m → cell R i < m → v i ∈ cutImage U R m) ∧
      (∀ i, window R i = m → ¬cell R i < m → v i ∈ (cutImage U R m)ᗮ) := by
  have hleft := Matrix.leftInverse_toEuclideanLin (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hsup : sites {i : Fin M | window R i < m} ⊔ sites {i | window R i = m} =
      sites {i | window R i ≤ m} := by
    rw [sites_sup]
    congr 1
    ext i
    simp [le_iff_lt_or_eq]
  obtain ⟨V, hV, hV'⟩ := exists_isometry_align_cut (sites {i | window R i < m})
    (sites {i | window R i = m}) (cutImage U R m) (sites {i | cell R i < m})
    (span_basisFun_image_le_orthogonal (Set.disjoint_left.mpr fun i hi hi' => hi.ne hi'))
    (sites_le_cutImage (Matrix.mem_unitaryGroup_iff.mp hU) hR hband m)
    (hsup ▸ cutImage_le_sites hR hband m)
    (sites_mono fun i hi => cell_lt_of_window_lt hR hi)
    (hsup ▸ sites_mono fun i hi => window_le_of_cell_lt hR hi)
    (equivMapOfInjective _ hleft.injective _).finrank_eq.symm
  let E := sites {i : Fin M | window R i = m}
  have hproj (i) (hi : window R i = m) :
      (E.orthogonalProjectionOnto (basisFun (Fin M) ℂ i) : EuclideanSpace ℂ (Fin M)) =
        basisFun (Fin M) ℂ i :=
    starProjection_eq_self_iff.mpr (basisFun_mem_sites hi)
  refine ⟨fun i => V (E.orthogonalProjectionOnto (basisFun (Fin M) ℂ i)), fun i => (V _).2,
    fun i j hi hj => ?_, fun i hi hc => hV _ ?_, fun i hi hc => hV' _ ?_⟩
  · rw [← coe_inner, V.inner_map_map, coe_inner, hproj i hi, hproj j hj]
    exact (basisFun (Fin M) ℂ).inner_eq_ite i j
  · rw [hproj i hi]
    exact basisFun_mem_sites hc
  · rw [hproj i hi]
    exact basisFun_mem_sites_orthogonal hc

/-- The window frames assemble to one orthonormal frame that is compatible with every cut. -/
private theorem exists_frame {U : Matrix (Fin M) (Fin M) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) {R : ℕ} (hR : 1 ≤ R) (hband : BandwidthLE U R) :
    ∃ v : Fin M → EuclideanSpace ℂ (Fin M), Orthonormal ℂ v ∧
      (∀ i, v i ∈ sites {k | window R k = window R i}) ∧
      (∀ i m, cell R i < m → v i ∈ cutImage U R m) ∧
      (∀ i m, ¬cell R i < m → v i ∈ (cutImage U R m)ᗮ) := by
  choose v hmem hinner hlow hhigh using exists_window_frame hU hR hband
  refine ⟨fun i => v (window R i) i, orthonormal_iff_ite.mpr fun i j => ?_, fun i => hmem _ i,
    fun i m hi => ?_, fun i m hi => ?_⟩
  · by_cases hij : window R i = window R j
    · rw [← hij]
      exact hinner _ i j rfl hij.symm
    · rw [ite_eq_right (ne_of_apply_ne _ hij)]
      have hdisj : Disjoint {k : Fin M | window R k = window R i}
          {k | window R k = window R j} :=
        Set.disjoint_left.mpr fun k hk hk' => hij (hk.symm.trans hk')
      exact (mem_orthogonal' _ _).mp (span_basisFun_image_le_orthogonal hdisj (hmem _ i)) _
        (hmem _ j)
  · obtain hlt | rfl := (window_le_of_cell_lt hR hi).lt_or_eq
    · have hsub : {k : Fin M | window R k = window R i} ⊆ {k | window R k < m} :=
        fun k hk => hk.trans_lt hlt
      exact sites_le_cutImage (Matrix.mem_unitaryGroup_iff.mp hU) hR hband m
        (sites_mono hsub (hmem _ i))
    · exact hlow _ i rfl hi
  · obtain hlt | rfl := (not_lt.mp (mt (cell_lt_of_window_lt hR) hi)).lt_or_eq
    · have hdisj : Disjoint {k : Fin M | window R k = window R i} {k | window R k ≤ m} :=
        Set.disjoint_left.mpr fun k hk hk' => (hlt.trans_eq hk.symm).not_ge hk'
      exact orthogonal_le (cutImage_le_sites hR hband m)
        (span_basisFun_image_le_orthogonal hdisj (hmem _ i))
    · exact hhigh _ i rfl hi

/-- A banded unitary on a finite line is the product of two staggered block-diagonal unitaries.
`module: banded-factorisation.two_layers` -/
theorem banded_unitary_eq_two_layers (U : Matrix (Fin M) (Fin M) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) (R : ℕ) (hR : 1 ≤ R)
    (hband : BandwidthLE U R) :
    ∃ B ∈ Matrix.unitaryGroup (Fin M) ℂ, ∃ C ∈ Matrix.unitaryGroup (Fin M) ℂ, U = Bᴴ * C ∧
      (∀ i j : Fin M, C i j ≠ 0 → i.val / (2 * R) = j.val / (2 * R)) ∧
      (∀ i j : Fin M, B i j ≠ 0 → (i.val + R) / (2 * R) = (j.val + R) / (2 * R)) := by
  obtain ⟨v, hv, hwindow, hlow, hhigh⟩ := exists_frame hU hR hband
  let D : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j => v j i
  have hD : D ∈ Matrix.unitaryGroup (Fin M) ℂ :=
    Matrix.mem_unitaryGroup_iff_orthonormal_col.mpr hv
  have hB : Dᴴ ∈ Matrix.unitaryGroup (Fin M) ℂ := Unitary.star_mem hD
  refine ⟨Dᴴ, hB, Dᴴ * U, mul_mem hB hU, ?_, fun i j hC => ?_, fun i j hB => ?_⟩
  · rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      show D * Dᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hD, Matrix.one_mul]
  · have hinner : inner ℂ (v i) (U.toEuclideanLin (basisFun (Fin M) ℂ j)) ≠ 0 := by
      rw [Matrix.toEuclideanLin_basisFun]
      exact (inner_matrix_col_col D U i j).trans_ne hC
    by_contra hne
    obtain hlt | hlt := lt_or_gt_of_ne hne
    · exact hinner ((mem_orthogonal _ _).mp (toEuclideanLin_basisFun_mem_cutImage_orthogonal
        (Matrix.mem_unitaryGroup_iff'.mp hU) (lt_irrefl (cell R j))) _ (hlow i _ hlt))
    · exact hinner ((mem_orthogonal' _ _).mp (hhigh i _ (lt_irrefl (cell R i))) _
        (mem_map_of_mem (basisFun_mem_sites hlt)))
  · by_contra hne
    exact star_ne_zero.mp hB (mem_span_basisFun_image.mp (hwindow i) j (Ne.symm hne))

/-- An anchored isometry completes to a banded unitary with two layers of local blocks.
`module: banded-factorisation.bank` -/
theorem exists_bank_two_layers (S : Matrix (Fin M) (Fin N) ℂ)
    (hS : Sᴴ * S = 1) (a : Fin N → ℤ) (ha : Monotone a) (r : ℕ) (hr : 1 ≤ r)
    (hsupp : ∀ i j, S i j ≠ 0 → |(i : ℤ) - a j| ≤ (r : ℤ)) :
    ∃ U ∈ Matrix.unitaryGroup (Fin M) ℂ, ∃ b : Fin N ↪o Fin M,
      ∃ B ∈ Matrix.unitaryGroup (Fin M) ℂ, ∃ C ∈ Matrix.unitaryGroup (Fin M) ℂ,
        (∀ i j, U i (b j) = S i j) ∧ (∀ j, |(b j : ℤ) - a j| ≤ (r : ℤ)) ∧
        BandwidthLE U (2 * r) ∧ U = Bᴴ * C ∧
        (∀ i j : Fin M, C i j ≠ 0 → i.val / (4 * r) = j.val / (4 * r)) ∧
        (∀ i j : Fin M, B i j ≠ 0 → (i.val + 2 * r) / (4 * r) = (j.val + 2 * r) / (4 * r)) := by
  obtain ⟨U, hU, b, hmatch, hslot, -, hband⟩ :=
    exists_unitary_completion_anchored S hS a ha r hsupp
  obtain ⟨B, hB, C, hC, hfact, hCblock, hBblock⟩ :=
    banded_unitary_eq_two_layers U hU (2 * r) (by omega) hband
  exact ⟨U, hU, b, B, hB, C, hC, hmatch, hslot, hband, hfact,
    by simpa [← Nat.mul_assoc] using hCblock, by simpa [← Nat.mul_assoc] using hBblock⟩

end CftAnyons.Modes
