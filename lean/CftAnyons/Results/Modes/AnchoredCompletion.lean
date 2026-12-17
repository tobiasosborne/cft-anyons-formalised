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

/-! # Completing an isometry with ordered support windows -/

@[expose] public section

open scoped Matrix
open Finset Submodule Module InnerProductSpace EuclideanSpace

namespace CftAnyons.Modes

open CftAnyons.Matrix (BandwidthLE)

variable {M N : ℕ}

private noncomputable abbrev coord {n : ℕ} (s : Set (Fin n)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  span ℂ (basisFun (Fin n) ℂ '' s)

private theorem finrank_coord {n : ℕ} (s : Finset (Fin n)) :
    finrank ℂ (coord (s : Set (Fin n))) = s.card := by
  have H : Set.range (fun i : s => basisFun (Fin n) ℂ i) =
      basisFun (Fin n) ℂ '' (s : Set (Fin n)) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
  change finrank ℂ (span ℂ _) = _
  rw [← H, finrank_span_eq_card, Fintype.card_coe]
  exact (basisFun _ ℂ).orthonormal.linearIndependent.comp _ Subtype.coe_injective

private theorem eq_finrank_comap {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℂ E] [Module ℂ F] (T : E →ₗ[ℂ] F) (A : F →ₗ[ℂ] E)
    (hAT : ∀ x, A (T x) = x) (P : Submodule ℂ F) :
    finrank ℂ (((LinearMap.id - T.comp A).domRestrict P).ker) =
      finrank ℂ (P.comap T) := by
  let e : P.comap T ≃ₗ[ℂ] ((LinearMap.id - T.comp A).domRestrict P).ker :=
    { toFun := fun x => ⟨⟨T x, x.property⟩, by
        change T x - T (A (T x)) = 0
        rw [hAT, sub_self]⟩
      invFun := fun x => ⟨A x.1, by
        have hx : (x.1 : F) - T (A x.1) = 0 := x.property
        change T (A x.1) ∈ P
        rw [← sub_eq_zero.mp hx]
        exact x.1.property⟩
      left_inv := fun x => Subtype.ext (hAT x)
      right_inv := fun x => Subtype.ext (Subtype.ext (sub_eq_zero.mp x.property).symm)
      map_add' := fun x y => Subtype.ext (Subtype.ext (T.map_add x y))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (T.map_smul c x)) }
  exact e.finrank_eq.symm

private theorem card_filter_orderEmbOfFin {A : Finset (Fin M)} (hA : A.card = N) (j : Fin N) :
    ((Iio (A.orderEmbOfFin hA j)).filter (· ∈ A)).card = j.val ∧
    ((Iic (A.orderEmbOfFin hA j)).filter (· ∈ A)).card = j.val + 1 := by
  let b := A.orderEmbOfFin hA
  have hr : Set.range b = (A : Set (Fin M)) := A.range_orderEmbOfFin hA
  have hm (k : Fin M) : k ∈ A ↔ k ∈ Set.range b := by rw [hr]; rfl
  have hlt : (Iio j).map b.toEmbedding = (Iio (b j)).filter (· ∈ A) := by
    ext k
    simp only [Finset.mem_map, mem_Iio, mem_filter]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨b.strictMono hu, (hm _).mpr (Set.mem_range_self u)⟩
    · rintro ⟨hk, hmem⟩
      obtain ⟨u, rfl⟩ := (hm _).mp hmem
      exact ⟨u, b.lt_iff_lt.mp hk, rfl⟩
  have hle : (Iic j).map b.toEmbedding = (Iic (b j)).filter (· ∈ A) := by
    ext k
    simp only [Finset.mem_map, mem_Iic, mem_filter]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨b.monotone hu, (hm _).mpr (Set.mem_range_self u)⟩
    · rintro ⟨hk, hmem⟩
      obtain ⟨u, rfl⟩ := (hm _).mp hmem
      exact ⟨u, b.le_iff_le.mp hk, rfl⟩
  change _ ∧ _
  rw [← hlt, ← hle, card_map, card_map, Fin.card_Iio, Fin.card_Iic]
  exact ⟨rfl, rfl⟩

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
  classical
  let T := S.toEuclideanLin
  let L := Sᴴ.toEuclideanLin
  let P := (1 - S * Sᴴ : Matrix (Fin M) (Fin M) ℂ)
  let Q := P.toEuclideanLin
  let e := basisFun (Fin M) ℂ
  let d := basisFun (Fin N) ℂ
  let f : Fin M → EuclideanSpace ℂ (Fin M) := fun i => Q (e i)
  let v := gramSchmidtNormed ℂ f
  let A := univ.filter fun k => v k = 0
  have hLT (x) : L (T x) = x := by
    have H := congrArg (fun Z : Matrix (Fin N) (Fin N) ℂ => Z.toEuclideanLin x) hS
    simpa [L, T, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using H
  have hQ : Q = LinearMap.id - T.comp L := by
    simp [Q, P, T, L, Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  have hself : Q.adjoint = Q := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simp [Q, P, Matrix.conjTranspose_mul]
  have hLQ : L.comp Q = 0 := by
    ext x
    simp [hQ, LinearMap.sub_apply, hLT]
  have hvSpan (p : Fin M) : v p ∈ span ℂ (f '' Set.Iic p) := by
    rw [← span_gramSchmidt_Iic, ← span_gramSchmidtNormed]
    exact subset_span ⟨p, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hvL (p : Fin M) : L (v p) = 0 := by
    apply (span_le.mpr ?_ : span ℂ (f '' Set.Iic p) ≤ L.ker) (hvSpan p)
    rintro _ ⟨i, -, rfl⟩
    exact DFunLike.congr_fun hLQ (e i)
  have hQv (p : Fin M) : Q (v p) = v p := by simp [hQ, hvL]
  have horthV := gramSchmidtNormed_orthonormal' (𝕜 := ℂ) f
  -- Rank-nullity counts the skipped pivots in a prefix.
  have hcount (s : Finset (Fin M))
      (hs : span ℂ (v '' (s : Set (Fin M))) = span ℂ (f '' (s : Set (Fin M)))) :
      (s.filter (· ∈ A)).card = finrank ℂ ((coord (s : Set (Fin M))).comap T) := by
    let F := Q.domRestrict (coord (s : Set (Fin M)))
    have hr : F.range = span ℂ (f '' (s : Set (Fin M))) := by
      rw [LinearMap.range_domRestrict, map_span, Set.image_image]
    have hdim := F.finrank_range_add_finrank_ker
    rw [hr, ← hs, finrank_coord] at hdim
    have hker : finrank ℂ F.ker = finrank ℂ ((coord (s : Set (Fin M))).comap T) := by
      have H := congrArg (fun q => finrank ℂ ((q.domRestrict (coord (s : Set (Fin M)))).ker)) hQ
      exact H.trans (eq_finrank_comap T L hLT _)
    have hc := finrank_span_gramSchmidtNormed_image_add_card_zeros (𝕜 := ℂ) f s
    have heq : s.filter (· ∈ A) = s.filter (fun k => gramSchmidtNormed ℂ f k = 0) := by
      ext k
      simp [A, v]
    rw [heq]
    rw [hker] at hdim
    exact Nat.add_left_cancel (hc.trans hdim.symm)
  have hA : A.card = N := by
    have h := hcount univ (by
      simp only [coe_univ, Set.image_univ]
      exact (span_gramSchmidtNormed_range (𝕜 := ℂ) f).trans (span_gramSchmidt ℂ f))
    have ht : coord (Set.univ : Set (Fin M)) = ⊤ := by
      change span ℂ (basisFun (Fin M) ℂ '' Set.univ) = ⊤
      rw [Set.image_univ, ← OrthonormalBasis.coe_toBasis, Basis.span_eq]
    rw [Finset.coe_univ, ht, comap_top, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h
    simpa using h
  let b := A.orderEmbOfFin hA
  have hb : Set.range b = (A : Set (Fin M)) := A.range_orderEmbOfFin hA
  -- Compare the number of skipped pivots with the number of eligible columns.
  have hslot (j : Fin N) : l j ≤ (b j : ℤ) ∧ (b j : ℤ) ≤ h j := by
    obtain ⟨hc₁, hc₂⟩ := card_filter_orderEmbOfFin hA j
    have hlt := hcount (Iio (b j)) (by
      rw [Finset.coe_Iio, span_gramSchmidtNormed, span_gramSchmidt_Iio])
    have hle := hcount (Iic (b j)) (by
      rw [Finset.coe_Iic, span_gramSchmidtNormed, span_gramSchmidt_Iic])
    constructor
    · by_contra! hbad
      have hinc : (coord (Set.Iic (b j))).comap T ≤ coord (Set.Iio j) := by
        intro x hx
        rw [EuclideanSpace.mem_span_basisFun_image]
        intro u hu
        have huu : j ≤ u := le_of_not_gt hu
        have hTx : T x ∈ coord (Set.Iic (b j)) := hx
        have hTx' := EuclideanSpace.mem_span_basisFun_image.mp hTx
        have hx' : L (T x) u = 0 := by
          change (Sᴴ *ᵥ (T x).ofLp) u = 0
          rw [Matrix.mulVec, dotProduct]
          apply sum_eq_zero
          intro i _
          by_cases hi : i ≤ b j
          · have hz : S i u = 0 := by
              by_contra hn
              have ha := (hsupp i u hn).1
              have hl' := hl huu
              have hi' : (i : ℤ) ≤ (b j : ℤ) := by exact_mod_cast hi
              omega
            simp [Matrix.conjTranspose_apply, hz]
          · simp [hTx' i hi]
        simpa [hLT] using hx'
      have hm := finrank_mono hinc
      rw [← Finset.coe_Iic, ← hle, hc₂, ← Finset.coe_Iio, finrank_coord, Fin.card_Iio] at hm
      omega
    · by_contra! hbad
      have hinc : coord (Set.Iic j) ≤ (coord (Set.Iio (b j))).comap T := by
        apply span_le.mpr
        rintro _ ⟨u, hu, rfl⟩
        change T (d u) ∈ coord (Set.Iio (b j))
        rw [EuclideanSpace.mem_span_basisFun_image]
        intro i hi
        change S.toEuclideanLin (d u) i = 0
        rw [Matrix.toEuclideanLin_basisFun]
        by_contra hn
        have ha := (hsupp i u hn).2
        have hh' : h u ≤ h j := hh hu
        have hi' : (b j : ℤ) ≤ (i : ℤ) := by exact_mod_cast le_of_not_gt hi
        omega
      have hm := finrank_mono hinc
      rw [← Finset.coe_Iio, ← hlt, hc₁, ← Finset.coe_Iic, finrank_coord, Fin.card_Iic] at hm
      omega
  have hdetail (k i : Fin M) (hi : v k i ≠ 0) :
      k ≤ i ∧ ((i : ℤ) ≤ (k : ℤ) ∨ ∃ j, l j ≤ (k : ℤ) ∧ (i : ℤ) ≤ h j) := by
    constructor
    · by_contra! hki
      have hmem : f i ∈ span ℂ (v '' Set.Iio k) := by
        rw [span_gramSchmidtNormed, span_gramSchmidt_Iio]
        exact subset_span ⟨i, hki, rfl⟩
      have hort : f i ∈ (ℂ ∙ v k)ᗮ := by
        apply (span_le.mpr ?_ : span ℂ (v '' Set.Iio k) ≤ (ℂ ∙ v k)ᗮ) hmem
        rintro _ ⟨u, hu, rfl⟩
        change v u ∈ (ℂ ∙ v k)ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        simp [v, gramSchmidtNormed, inner_smul_left, inner_smul_right,
          gramSchmidt_orthogonal ℂ f (Set.mem_Iio.mp hu).ne']
      have hzero : inner ℂ (e i) (v k) = 0 := by
        calc
          inner ℂ (e i) (v k) = inner ℂ (e i) (Q.adjoint (v k)) := by rw [hself, hQv]
          _ = inner ℂ (f i) (v k) := Q.adjoint_inner_right _ _
          _ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hort
      exact hi (by simpa [e, basisFun_apply, inner_single_left] using hzero)
    · by_cases hik : i ≤ k
      · exact Or.inl (by exact_mod_cast hik)
      · right
        by_contra! hnone
        have hz : v k ∈ coord ({i}ᶜ : Set (Fin M)) := by
          apply (span_le.mpr ?_ : span ℂ (f '' Set.Iic k) ≤ _) (hvSpan k)
          rintro _ ⟨u, hu, rfl⟩
          apply EuclideanSpace.mem_span_basisFun_image.mpr
          intro t ht
          have ht' : t = i := by simpa using ht
          subst t
          change P.toEuclideanLin (e u) i = 0
          rw [Matrix.toEuclideanLin_basisFun]
          have hiu : i ≠ u := fun H => hik (H ▸ hu)
          change (1 : Matrix (Fin M) (Fin M) ℂ) i u - (S * Sᴴ) i u = 0
          rw [Matrix.one_apply_ne hiu, Matrix.mul_apply]
          simp only [zero_sub, neg_eq_zero]
          apply sum_eq_zero
          intro j _
          by_cases hj : S u j = 0
          · simp [Matrix.conjTranspose_apply, hj]
          · have hj' := (hsupp u j hj).1
            have hu' : (u : ℤ) ≤ (k : ℤ) := by exact_mod_cast hu
            have hs0 : S i j = 0 := by
              by_contra hnz
              have := (hsupp i j hnz).2
              exact (not_lt_of_ge this) (hnone j (hj'.trans hu'))
            simp [hs0]
        exact hi (EuclideanSpace.mem_span_basisFun_image.mp hz i (by simp))
  let cols : Fin M → EuclideanSpace ℂ (Fin M) := fun k =>
    if hk : k ∈ Set.range b then T (d (Classical.choose hk)) else v k
  have hcols_b (j : Fin N) : cols (b j) = T (d j) := by
    have hj : b j ∈ Set.range b := Set.mem_range_self j
    simp only [cols, hj, ↓reduceDIte]
    rw [b.injective (Classical.choose_spec hj)]
  have hcols_v (k : Fin M) (hk : k ∉ Set.range b) : cols k = v k := dite_eq_right hk
  have hOrth : Orthonormal ℂ cols := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i ∈ Set.range b
    · obtain ⟨u, rfl⟩ := hi
      rw [hcols_b]
      by_cases hj : j ∈ Set.range b
      · obtain ⟨z, rfl⟩ := hj
        rw [hcols_b, Matrix.inner_toEuclideanLin_basisFun, hS]
        simp [Matrix.one_apply, b.injective.eq_iff]
      · rw [hcols_v _ hj, ← LinearMap.adjoint_inner_right]
        have hAdj : T.adjoint = L := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint S).symm
        have hne : b u ≠ j := fun H => hj ⟨u, H⟩
        simp [hAdj, hvL, hne]
    · rw [hcols_v _ hi]
      by_cases hj : j ∈ Set.range b
      · obtain ⟨z, rfl⟩ := hj
        rw [hcols_b, ← inner_conj_symm]
        have hAdj : T.adjoint = L := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint S).symm
        have hne : i ≠ b z := fun H => hi ⟨z, H.symm⟩
        simp [← LinearMap.adjoint_inner_right, hAdj, hvL, hne]
      · rw [hcols_v _ hj]
        have hp (k) (hk : k ∉ Set.range b) : v k ≠ 0 := by simpa [hb, A] using hk
        simpa using (orthonormal_iff_ite.mp horthV ⟨i, hp i hi⟩ ⟨j, hp j hj⟩)
  let U : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i k => cols k i
  have hUcol (k : Fin M) : U.toEuclideanLin (e k) = cols k := by
    ext i
    exact Matrix.toEuclideanLin_basisFun U k i
  have hU : U ∈ Matrix.unitaryGroup (Fin M) ℂ := by
    apply Matrix.mem_unitaryGroup_of_orthonormal_columns
    change Orthonormal ℂ (fun k => U.toEuclideanLin (e k))
    rwa [show (fun k => U.toEuclideanLin (e k)) = cols from funext hUcol]
  have hagree (i j) : U i (b j) = S i j := by
    change cols (b j) i = _
    rw [hcols_b, Matrix.toEuclideanLin_basisFun]
  have hdet (k) (hk : k ∉ Set.range b) (i) (hi : U i k ≠ 0) := by
    change cols k i ≠ 0 at hi
    rw [hcols_v k hk] at hi
    exact hdetail k i hi
  refine ⟨U, hU, b, hagree, hslot, hdet, ?_⟩
  intro i k hd
  by_contra hn
  by_cases hk : k ∈ Set.range b
  · obtain ⟨j, rfl⟩ := hk
    rw [hagree] at hn
    obtain ⟨hi₀, hi₁⟩ := hsupp i j hn
    obtain ⟨hk₀, hk₁⟩ := hslot j
    have := hw j
    rw [abs_sub_comm] at hd
    exact (not_lt_of_ge (abs_le.mpr (by constructor <;> omega))) hd
  · obtain ⟨hki, hi | ⟨j, hz, hi⟩⟩ := hdet k hk i hn
    all_goals
      have hki' : (k : ℤ) ≤ (i : ℤ) := by exact_mod_cast hki
      rw [abs_of_nonneg (sub_nonneg.mpr hki')] at hd
    · omega
    · have := hw j
      omega

/-- An isometry with nondecreasing anchors admits an ordered unitary completion of twice the
input radius. `module: anchored-completion.anchored` -/
theorem exists_unitary_completion_anchored (S : Matrix (Fin M) (Fin N) ℂ)
    (hS : Sᴴ * S = 1) (a : Fin N → ℤ) (ha : Monotone a) (r : ℕ)
    (hsupp : ∀ i j, S i j ≠ 0 → |(i : ℤ) - a j| ≤ (r : ℤ)) :
    ∃ U ∈ Matrix.unitaryGroup (Fin M) ℂ, ∃ b : Fin N ↪o Fin M,
      (∀ i j, U i (b j) = S i j) ∧ (∀ j, |(b j : ℤ) - a j| ≤ (r : ℤ)) ∧
      (∀ k, k ∉ Set.range b → ∀ i, U i k ≠ 0 →
        k ≤ i ∧ (i : ℤ) ≤ (k : ℤ) + 2 * (r : ℤ)) ∧ BandwidthLE U (2 * r) := by
  let l := fun j => a j - (r : ℤ)
  let h := fun j => a j + (r : ℤ)
  obtain ⟨U, hU, b, hagree, hslot, hdet, hband⟩ :=
    exists_unitary_completion_ordered S hS l h
      (fun _ _ hij => sub_le_sub_right (ha hij) _) (fun _ _ hij => add_le_add_left (ha hij) _)
      (fun i j hij => by
        have := abs_le.mp (hsupp i j hij)
        dsimp [l, h]
        omega)
      (2 * r) (fun j => by dsimp [h, l]; omega)
  refine ⟨U, hU, b, hagree, ?_, ?_, hband⟩
  · intro j
    have hs := hslot j
    dsimp [l, h] at hs
    exact abs_le.mpr (by constructor <;> omega)
  · intro k hk i hi
    obtain ⟨hki, hle | ⟨j, hj, hij⟩⟩ := hdet k hk i hi
    · exact ⟨hki, by omega⟩
    · dsimp [l] at hj
      dsimp [h] at hij
      exact ⟨hki, by omega⟩

end CftAnyons.Modes
