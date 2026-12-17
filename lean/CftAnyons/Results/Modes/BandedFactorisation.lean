/-
Copyright (c) 2026 Tobias J. Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias J. Osborne
-/
module

public import CftAnyons.Results.Modes.AnchoredCompletion
public import CftAnyons.ForMathlib.OrthogonalSubmoduleCut

/-! # Two block-diagonal layers for a banded unitary -/

@[expose] public section

open scoped Matrix
open Submodule Module EuclideanSpace

namespace CftAnyons.Modes

open CftAnyons.Matrix (BandwidthLE)

variable {M N : ℕ}

private noncomputable abbrev sites (s : Set (Fin M)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin M)) :=
  span ℂ (basisFun (Fin M) ℂ '' s)

private theorem basis_mem_sites {s : Set (Fin M)} {i : Fin M} (hi : i ∈ s) :
    basisFun (Fin M) ℂ i ∈ sites s := subset_span ⟨i, hi, rfl⟩

private theorem basis_mem_sites_orthogonal {s : Set (Fin M)} {i : Fin M} (hi : i ∉ s) :
    basisFun (Fin M) ℂ i ∈ (sites s)ᗮ :=
  span_basisFun_image_le_orthogonal
    (Set.disjoint_left.mpr fun k (hk : k ∈ ({i} : Set (Fin M))) ht =>
      hi ((Set.mem_singleton_iff.mp hk) ▸ ht))
    (basis_mem_sites (Set.mem_singleton i))

private theorem sites_mono {s t : Set (Fin M)} (hst : s ⊆ t) : sites s ≤ sites t :=
  span_mono (Set.image_mono hst)

private theorem sites_union (s t : Set (Fin M)) : sites (s ∪ t) = sites s ⊔ sites t := by
  change span ℂ (basisFun (Fin M) ℂ '' (s ∪ t)) = _
  rw [Set.image_union, span_union]

/-- A banded unitary on a finite line is the product of two staggered block-diagonal unitaries.
`module: banded-factorisation.two_layers` -/
theorem banded_unitary_eq_two_layers (U : Matrix (Fin M) (Fin M) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ) (R : ℕ) (hR : 1 ≤ R)
    (hband : BandwidthLE U R) :
    ∃ B ∈ Matrix.unitaryGroup (Fin M) ℂ, ∃ C ∈ Matrix.unitaryGroup (Fin M) ℂ, U = Bᴴ * C ∧
      (∀ i j : Fin M, C i j ≠ 0 → i.val / (2 * R) = j.val / (2 * R)) ∧
      (∀ i j : Fin M, B i j ≠ 0 → (i.val + R) / (2 * R) = (j.val + R) / (2 * R)) := by
  classical
  let d := 2 * R
  let f : Fin M → ℕ := fun i => (i.val + R) / d
  let g : Fin M → ℕ := fun i => i.val / d
  let e := basisFun (Fin M) ℂ
  let T := U.toEuclideanLin
  let A := Uᴴ.toEuclideanLin
  have hd : 0 < d := by dsimp [d]; omega
  have hfg (i : Fin M) (m : ℕ) : f i < m ↔ i.val + R < m * d :=
    Nat.div_lt_iff_lt_mul hd
  have hgg (i : Fin M) (m : ℕ) : g i < m ↔ i.val < m * d :=
    Nat.div_lt_iff_lt_mul hd
  have hatt : T.adjoint = A := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint U).symm
  have hTU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hAU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hTA (x) : T (A x) = x := by
    have H := congrArg (fun Z : Matrix (Fin M) (Fin M) ℂ => Z.toEuclideanLin x) hTU
    simpa [T, A, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using H
  have hAT (x) : A (T x) = x := by
    have H := congrArg (fun Z : Matrix (Fin M) (Fin M) ℂ => Z.toEuclideanLin x) hAU
    simpa [T, A, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using H
  let TE := LinearEquiv.ofBijective T
    ⟨Function.LeftInverse.injective hAT, Function.RightInverse.surjective hTA⟩
  -- At cut m * d, P is the prefix before the shifted fibre E, and J includes E.
  let P (m : ℕ) := sites {i | f i < m}
  let E (m : ℕ) := sites {i | f i = m}
  let J (m : ℕ) := sites {i | f i ≤ m}
  let G (m : ℕ) := sites {i | g i < m}
  let F (m : ℕ) := (G m).map T
  have hPJ (m) : P m ⊔ E m = J m := by
    rw [← sites_union]
    congr 1
    ext i
    change (f i < m ∨ f i = m) ↔ f i ≤ m
    exact le_iff_lt_or_eq.symm
  have hPO (m) : P m ≤ (E m)ᗮ :=
    span_basisFun_image_le_orthogonal
      (Set.disjoint_left.mpr fun i hi ht => (ne_of_lt hi) ht)
  have hPG (m) : P m ≤ G m := sites_mono fun i (hi : f i < m) =>
    (hgg i m).mpr (by have := (hfg i m).mp hi; omega)
  have hshift (i m) (hi : g i < m) : f i ≤ m := by
    apply Nat.lt_succ_iff.mp ((hfg i (m + 1)).mpr ?_)
    have := (hgg i m).mp hi
    rw [Nat.add_mul, one_mul]
    dsimp [d] at *
    omega
  have hGJ (m) : G m ≤ J m := sites_mono fun i hi => hshift i m hi
  have hPF (m) : P m ≤ F m := by
    apply span_le.mpr
    rintro _ ⟨i, (hi : f i < m), rfl⟩
    change e i ∈ (G m).map T
    refine Submodule.mem_map.mpr ⟨A (e i), ?_, hTA _⟩
    apply EuclideanSpace.mem_span_basisFun_image.mpr
    intro j (hj : ¬g j < m)
    change Uᴴ.toEuclideanLin (e i) j = 0
    rw [Matrix.toEuclideanLin_basisFun, Matrix.conjTranspose_apply]
    have hi' := (hfg i m).mp hi
    have hj' : m * d ≤ j.val := Nat.le_of_not_gt (fun H => hj ((hgg j m).mpr H))
    rw [hband i j (by
      have hh : (i : ℤ) - (j : ℤ) < -(R : ℤ) := by omega
      rw [abs_of_neg (by omega)]
      omega), star_zero]
  have hFJ (m) : F m ≤ J m := by
    apply map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro _ ⟨j, (hj : g j < m), rfl⟩
    change T (e j) ∈ J m
    apply EuclideanSpace.mem_span_basisFun_image.mpr
    intro i (hi : ¬f i ≤ m)
    change U.toEuclideanLin (e j) i = 0
    rw [Matrix.toEuclideanLin_basisFun]
    apply hband
    have hj' := (hgg j m).mp hj
    have hi' : (m + 1) * d ≤ i.val + R :=
      Nat.le_of_not_gt (fun H => hi (Nat.lt_succ_iff.mp ((hfg i (m + 1)).mpr H)))
    have hh : (R : ℤ) < (i : ℤ) - (j : ℤ) := by
      rw [Nat.add_mul, one_mul] at hi'
      dsimp [d] at *
      omega
    rwa [abs_of_nonneg (by omega)]
  have hdim (m) : finrank ℂ (F m) = finrank ℂ (G m) := TE.finrank_map_eq _
  have hlocal (m : ℕ) :=
    exists_isometry_align_cut (P m) (E m) (F m) (G m) (hPO m) (hPF m)
      (by rw [hPJ]; exact hFJ m) (hPG m) (by rw [hPJ]; exact hGJ m) (hdim m)
  -- Assemble the inverse of the shifted layer using the local isometries on the fibres.
  choose V hVL hVR using hlocal
  let x (i : Fin M) : E (f i) := ⟨e i, basis_mem_sites rfl⟩
  let v (i : Fin M) : EuclideanSpace ℂ (Fin M) := V (f i) (x i)
  have hvE (i) : v i ∈ E (f i) := (V (f i) (x i)).property
  have hvL (i m) (hi : g i < m) : v i ∈ F m := by
    rcases lt_trichotomy (f i) m with hlt | heq | hgt
    · apply hPF m
      apply sites_mono (s := {j | f j = f i}) (t := {j | f j < m}) _ (hvE i)
      intro j (hj : f j = f i)
      exact show f j < m from hj.symm ▸ hlt
    · have H : v i ∈ F (f i) :=
        hVL (f i) (x i) (basis_mem_sites (s := {j | g j < f i})
          (show g i < f i by rwa [heq]))
      simpa only [heq] using H
    · exact False.elim ((not_le_of_gt hgt) (hshift i m hi))
  have hvR (i m) (hi : ¬g i < m) : v i ∈ (F m)ᗮ := by
    rcases lt_trichotomy (f i) m with hlt | heq | hgt
    · exact False.elim (hi ((hgg i m).mpr (by have := (hfg i m).mp hlt; omega)))
    · have H : v i ∈ (F (f i))ᗮ :=
        hVR (f i) (x i) (basis_mem_sites_orthogonal (s := {j | g j < f i})
          (show ¬g i < f i by rwa [heq]))
      simpa only [heq] using H
    · apply orthogonal_le (hFJ m)
      exact span_basisFun_image_le_orthogonal (Set.disjoint_left.mpr
        fun j (hj : f j = f i) (ht : f j ≤ m) => (not_le_of_gt hgt) (hj ▸ ht)) (hvE i)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : f i = f j
    · have eq_inner (k : ℕ) (xi xj : E k) :
          inner ℂ ((V k xi : E k) : EuclideanSpace ℂ (Fin M))
            ((V k xj : E k) : EuclideanSpace ℂ (Fin M)) =
          inner ℂ (xi : EuclideanSpace ℂ (Fin M)) (xj : EuclideanSpace ℂ (Fin M)) :=
        (V k).inner_map_map xi xj
      have H : ∀ k (hk : f j = k), ∀ (z : E k),
          (z : EuclideanSpace ℂ (Fin M)) = e j →
          inner ℂ (v i) ((V k z : E k) : EuclideanSpace ℂ (Fin M)) = if i = j then 1 else 0 := by
        intro k hk z hz
        subst k
        revert z
        rw [← hij]
        intro z hz
        rw [show v i = (V (f i) (x i) : E (f i)) from rfl, eq_inner]
        change inner ℂ (e i) (z : EuclideanSpace ℂ (Fin M)) = _
        rw [hz]
        exact e.inner_eq_ite i j
      exact H (f j) rfl (x j) rfl
    · have ho : v j ∈ (E (f i))ᗮ :=
        span_basisFun_image_le_orthogonal (Set.disjoint_left.mpr
          fun k (hk : f k = f j) (ht : f k = f i) => hij (ht.symm.trans hk)) (hvE j)
      rw [ite_eq_right (fun H => hij (congrArg f H))]
      exact (mem_orthogonal _ _).mp ho _ (hvE i)
  let D : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j => v j i
  have hDcol (i : Fin M) : D.toEuclideanLin (e i) = v i := by
    ext j
    exact Matrix.toEuclideanLin_basisFun D i j
  have hD : D ∈ Matrix.unitaryGroup (Fin M) ℂ := by
    apply Matrix.mem_unitaryGroup_of_orthonormal_columns
    change Orthonormal ℂ (fun i => D.toEuclideanLin (e i))
    rwa [show (fun i => D.toEuclideanLin (e i)) = v from funext hDcol]
  let B := Dᴴ
  let C := B * U
  have hB : B ∈ Matrix.unitaryGroup (Fin M) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change Bᴴ * B = 1
    have H : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD
    simpa [B] using H
  have hC : C ∈ Matrix.unitaryGroup (Fin M) ℂ := (Matrix.unitaryGroup _ _).mul_mem hB hU
  refine ⟨B, hB, C, hC, ?_, ?_, ?_⟩
  · have H : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
    change U = Bᴴ * (B * U)
    rw [← Matrix.mul_assoc, H, one_mul]
  · intro i j hCij
    have hc : inner ℂ (v i) (T (e j)) ≠ 0 := by
      rwa [← hDcol, Matrix.inner_toEuclideanLin_basisFun]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hij
    · have hmem := hvL i (g j) hij
      have hj' : T (e j) ∈ (F (g j))ᗮ := by
        apply (mem_orthogonal _ _).mpr
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
        have hAdj : A (T (e j)) = e j := hAT _
        rw [← T.adjoint_inner_right, hatt, hAdj]
        have hnot : j ∉ {k | g k < g j} := by
          change ¬g j < g j
          exact lt_irrefl _
        exact (mem_orthogonal _ _).mp (basis_mem_sites_orthogonal hnot) z hz
      exact hc ((mem_orthogonal _ _).mp hj' _ hmem)
    · have hj' : T (e j) ∈ F (g i) :=
        Submodule.mem_map.mpr ⟨e j, basis_mem_sites hij, rfl⟩
      exact hc ((mem_orthogonal' _ _).mp (hvR i (g i) (lt_irrefl _)) _ hj')
  · intro i j hBij
    by_contra hne
    have hzero := EuclideanSpace.mem_span_basisFun_image.mp (hvE i) j (Ne.symm hne)
    change star (v i j) ≠ 0 at hBij
    exact hBij (by rw [hzero, star_zero])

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
