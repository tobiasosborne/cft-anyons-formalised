/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.BoundedListBlocks
public import CftAnyons.ForMathlib.OrthonormalDiagonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import CftAnyons.ForMathlib.EuclideanCoordinates
import CftAnyons.ForMathlib.PiLpBlocks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The two block operators for the alternating register -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons.AlternatingRegister

open List.Bounded

noncomputable section

private abbrev Words (q n : ℕ) := List.Bounded (Fin q) n
private abbrev H (q n : ℕ) := EuclideanSpace ℂ (Words q n)
private abbrev F (q : ℕ) := EuclideanSpace ℂ (Fin (q + 1))

variable {q n : ℕ}

private def emptyWord : Words q n := ⟨[], Nat.zero_le _⟩

private abbrev δ (u : Words q n) : H q n := EuclideanSpace.basisFun _ ℂ u

private def layer (r : ℕ) : Submodule ℂ (H q n) :=
  Submodule.span ℂ (δ '' {u | u.val.length = r})

private theorem layer_orth {r s : ℕ} (hrs : r ≠ s)
    {x y : H q n} (hx : x ∈ layer r) (hy : y ∈ layer s) : ⟪x, y⟫_ℂ = 0 := by
  apply PiLp.inner_eq_zero_of_disjoint
  intro u
  by_cases hu : u.val.length = r
  · exact Or.inr (EuclideanSpace.mem_span_basisFun_image.mp hy u (by simpa [hu] using hrs))
  · exact Or.inl (EuclideanSpace.mem_span_basisFun_image.mp hx u hu)

private abbrev BlockSpace (c : Fin 2) :=
  PiLp 2 fun i : Block (Fin q) n c ↦ EuclideanSpace ℂ (Fin (size i))

private def standardBasis (c : Fin 2) :
    OrthonormalBasis (Σ i : Block (Fin q) n c, Fin (size i)) ℂ (BlockSpace (q := q) (n := n) c) :=
  Pi.orthonormalBasis fun _ ↦ EuclideanSpace.basisFun _ ℂ

private def blockIsometry (c : Fin 2) : BlockSpace (q := q) (n := n) c ≃ₗᵢ[ℂ] H q n :=
  (standardBasis c).equiv (EuclideanSpace.basisFun _ ℂ) equivBlocks

private theorem blockIsometry_repr (c : Fin 2) (x : BlockSpace (q := q) (n := n) c)
    (i : Block (Fin q) n c) (j : Fin (size i)) :
    blockIsometry c x (equivBlocks ⟨i, j⟩) = x i j := by
  change (EuclideanSpace.basisFun _ ℂ).repr (blockIsometry c x) (equivBlocks ⟨i, j⟩) = _
  simp only [blockIsometry, OrthonormalBasis.equiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  change (standardBasis c).repr x (equivBlocks.symm (equivBlocks ⟨i, j⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem blockIsometry_single_basis (c : Fin 2) (i : Block (Fin q) n c)
    (j : Fin (size i)) :
    blockIsometry c (PiLp.single 2 i (EuclideanSpace.basisFun _ ℂ j)) =
      δ (equivBlocks ⟨i, j⟩) := by
  have he := (standardBasis c).equiv_apply_basis (EuclideanSpace.basisFun _ ℂ) equivBlocks ⟨i, j⟩
  simpa only [blockIsometry, standardBasis, Pi.orthonormalBasis_apply] using he

private def blockBasis (B : OrthonormalBasis (Fin (q + 1)) ℂ (F q)) {c : Fin 2} :
    (i : Block (Fin q) n c) → OrthonormalBasis (Fin (size i)) ℂ (EuclideanSpace ℂ (Fin (size i)))
  | .inl _ => B
  | .inr _ => EuclideanSpace.basisFun _ ℂ

private def eigenbasis (c : Fin 2) (B : OrthonormalBasis (Fin (q + 1)) ℂ (F q)) :
    OrthonormalBasis (Σ i : Block (Fin q) n c, Fin (size i)) ℂ (H q n) :=
  (Pi.orthonormalBasis (blockBasis B)).map (blockIsometry c)

private def energy (a : ℝ) (lam : Fin (q + 1) → ℝ) {c : Fin 2} :
    (Σ i : Block (Fin q) n c, Fin (size i)) → ℝ
  | ⟨.inl _, j⟩ => lam j
  | ⟨.inr u, _⟩ => if u.val.val = [] then 0 else a

private def generator (a : ℝ) (lam : Fin (q + 1) → ℝ)
    (B : OrthonormalBasis (Fin (q + 1)) ℂ (F q)) (c : Fin 2) : H q n →L[ℂ] H q n :=
  (eigenbasis c B).diagonalCLM fun i ↦ (energy a lam i : ℂ)

private theorem repr_eigenbasis (c : Fin 2) (B : OrthonormalBasis (Fin (q + 1)) ℂ (F q))
    (x : BlockSpace (q := q) (n := n) c) (i : Block (Fin q) n c) (j : Fin (size i)) :
    (eigenbasis c B).repr (blockIsometry c x) ⟨i, j⟩ = (blockBasis B i).repr (x i) j := by
  change (Pi.orthonormalBasis (blockBasis B)).repr
    ((blockIsometry c).symm (blockIsometry c x)) ⟨i, j⟩ = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

private theorem diagonal_single (c : Fin 2) (B : OrthonormalBasis (Fin (q + 1)) ℂ (F q))
    (z : (Σ i : Block (Fin q) n c, Fin (size i)) → ℂ)
    (i : Block (Fin q) n c) (v : EuclideanSpace ℂ (Fin (size i))) :
    (eigenbasis c B).diagonalCLM z (blockIsometry c (PiLp.single 2 i v)) =
      blockIsometry c (PiLp.single 2 i ((blockBasis B i).diagonalCLM (fun j ↦ z ⟨i, j⟩) v)) := by
  apply (eigenbasis c B).repr.injective
  ext ⟨k, j⟩
  rw [OrthonormalBasis.repr_diagonalCLM, repr_eigenbasis, repr_eigenbasis]
  by_cases h : k = i
  · subst k
    simp [OrthonormalBasis.repr_diagonalCLM]
  · simp [PiLp.single_eq_of_ne _ h]

private theorem first_basis_with_weights (w : Fin (q + 1) → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    ∃ B : OrthonormalBasis (Fin (q + 1)) ℂ (F q), ∀ z : Fin (q + 1) → ℂ,
      B.diagonalCLM z (EuclideanSpace.basisFun _ ℂ 0) 0 = ∑ i, (w i : ℂ) * z i := by
  let o : F q := WithLp.toLp 2 (fun i ↦ (√(w i) : ℂ))
  have ho : ‖o‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change √(∑ i, ‖(√(w i) : ℂ)‖ ^ 2) = 1
    simp [Real.sq_sqrt, hw, hw1]
  obtain ⟨B', hB'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin (q + 1)) (𝕜 := ℂ) (E := F q) (s := {0}) (v := fun _ ↦ o) (by simp)
    (by simp [ho])
  let B : OrthonormalBasis (Fin (q + 1)) ℂ (F q) := ⟨B'.repr.symm⟩
  have hB : B.repr (EuclideanSpace.basisFun _ ℂ 0) = o := by
    change B'.repr.symm (EuclideanSpace.basisFun _ ℂ 0) = _
    rw [EuclideanSpace.basisFun_apply, ← B'.repr_self 0,
      LinearIsometryEquiv.symm_apply_apply]
    exact hB' 0 (Set.mem_singleton _)
  refine ⟨B, fun z ↦ ?_⟩
  let e : F q := EuclideanSpace.basisFun _ ℂ 0
  change (B.diagonalCLM z e) 0 = _
  rw [← EuclideanSpace.basisFun_repr, OrthonormalBasis.repr_apply_apply,
    ← B.repr.inner_map_map e (B.diagonalCLM z e), PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [OrthonormalBasis.repr_diagonalCLM, hB]
  change ⟪(√(w i) : ℂ), z i * (√(w i) : ℂ)⟫_ℂ = _
  rw [RCLike.inner_apply, Complex.conj_ofReal, mul_assoc, ← Complex.ofReal_mul,
    ← pow_two, Real.sq_sqrt (hw i), mul_comm]

private theorem phase_norm (t r : ℝ) : ‖Complex.exp (Complex.I * t * r)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

private theorem generator_evolution (a : ℝ) (lam : Fin (q + 1) → ℝ)
    (B : OrthonormalBasis (Fin (q + 1)) ℂ (F q)) (c : Fin 2) (t : ℝ) :
    NormedSpace.exp ((Complex.I * t) • generator (n := n) a lam B c) =
      (eigenbasis c B).diagonalCLM (fun i ↦ Complex.exp (Complex.I * t * energy a lam i)) :=
  (eigenbasis c B).exp_smul_diagonalCLM (energy a lam) (Complex.I * t)

private theorem base_evolution (a : ℝ) (lam : Fin (q + 1) → ℝ)
    (B : OrthonormalBasis (Fin (q + 1)) ℂ (F q)) {c : Fin 2} (u : Base (Fin q) n c) (t : ℝ) :
    NormedSpace.exp ((Complex.I * t) • generator a lam B c) (δ u.val) =
      blockIsometry c (PiLp.single 2 (.inl u)
        (B.diagonalCLM (fun i ↦ Complex.exp (Complex.I * t * lam i))
          (EuclideanSpace.basisFun _ ℂ 0))) := by
  have he := blockIsometry_single_basis c (.inl u) 0
  rw [equivBlocks_apply] at he
  change blockIsometry c (PiLp.single 2 (.inl u) (EuclideanSpace.basisFun _ ℂ 0)) = δ u.val at he
  rw [generator_evolution, ← he, diagonal_single]
  rfl

private theorem base_remainder (a : ℝ) (lam : Fin (q + 1) → ℝ)
    (B : OrthonormalBasis (Fin (q + 1)) ℂ (F q)) (φ : ℝ → ℂ)
    (hB : ∀ t : ℝ, B.diagonalCLM (fun i ↦ Complex.exp (Complex.I * t * lam i))
      (EuclideanSpace.basisFun _ ℂ 0) 0 = φ t)
    {c : Fin 2} (u : Base (Fin q) n c) (t : ℝ) :
    NormedSpace.exp ((Complex.I * t) • generator a lam B c) (δ u.val) -
      φ t • δ u.val ∈ layer (u.val.val.length + 1) := by
  apply EuclideanSpace.mem_span_basisFun_image.mpr
  intro v hv
  obtain ⟨⟨i, j⟩, rfl⟩ := (equivBlocks (c := c)).surjective v
  have he := blockIsometry_single_basis c (.inl u) 0
  rw [equivBlocks_apply] at he
  change blockIsometry c (PiLp.single 2 (.inl u) (EuclideanSpace.basisFun _ ℂ 0)) = δ u.val at he
  rw [base_evolution, ← he]
  change blockIsometry c (PiLp.single 2 (.inl u) _) (equivBlocks ⟨i, j⟩) -
    φ t * blockIsometry c (PiLp.single 2 (.inl u) _) (equivBlocks ⟨i, j⟩) = 0
  rw [blockIsometry_repr, blockIsometry_repr]
  by_cases hi : i = .inl u
  · subst i
    revert hv
    refine Fin.cases ?_ (fun s ↦ ?_) j
    · intro _
      rw [PiLp.single_eq_same, PiLp.single_eq_same, hB]
      simp
    · intro hs
      exact False.elim (hs (by rw [equivBlocks_apply]; rfl))
  · simp [PiLp.single_eq_of_ne _ hi]

private theorem generator_bounds (a b : ℝ) (hab : a ≤ b) (lam : Fin (q + 1) → ℝ)
    (hl : ∀ i, a ≤ lam i ∧ lam i ≤ b) (hn : 1 ≤ n)
    (B : OrthonormalBasis (Fin (q + 1)) ℂ (F q)) (c : Fin 2) :
    let e : H q n := δ emptyWord
    let C := (1 : H q n →L[ℂ] H q n) - if c = 1 then (ℂ ∙ e).starProjection else 0
    a • C ≤ generator a lam B c ∧ generator a lam B c ≤ b • C := by
  classical
  let e : H q n := δ emptyWord
  let C := (1 : H q n →L[ℂ] H q n) - if c = 1 then (ℂ ∙ e).starProjection else 0
  let Bc := eigenbasis (n := n) c B
  let isEmpty : (Σ i : Block (Fin q) n c, Fin (size i)) → Prop
    | ⟨.inl _, _⟩ => False
    | ⟨.inr u, _⟩ => u.val.val = []
  let m (i) : ℝ := if isEmpty i then 0 else 1
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun _ ℂ).norm_eq_one _
  have hp := Submodule.starProjection_unit_singleton ℂ he
  have hroot : ∀ u : Singleton (Fin q) n c, u.val.val = [] → c = 1 := by
    intro u hu
    have hc := c.isLt
    have hs := u.property.1
    simp [hu, show 0 < n by omega] at hs
    exact Fin.ext (by omega)
  have heigen : ∀ i, C (Bc i) = (m i : ℂ) • Bc i := by
    intro i
    rcases i with ⟨u | u, j⟩
    · have horth : c = 1 → ⟪e, Bc ⟨.inl u, j⟩⟫_ℂ = 0 := by
        intro hc
        let v : Singleton (Fin q) n c := ⟨emptyWord, by simp [emptyWord, hc]⟩
        have hδ := blockIsometry_single_basis c (.inr v) 0
        rw [equivBlocks_apply] at hδ
        change blockIsometry c (PiLp.single 2 (.inr v) (EuclideanSpace.basisFun _ ℂ 0)) = e at hδ
        rw [← hδ]
        change ⟪blockIsometry c (PiLp.single 2 (.inr v) _),
          blockIsometry c (Pi.orthonormalBasis (blockBasis B) ⟨.inl u, j⟩)⟫_ℂ = _
        rw [LinearIsometryEquiv.inner_map_map, Pi.orthonormalBasis_apply, PiLp.inner_single_left]
        simp [PiLp.single_eq_of_ne]
      by_cases hc : c = 1
      · simp [C, hc, m, isEmpty, hp, horth hc]
      · simp [C, hc, m, isEmpty]
    · have hδ : Bc ⟨.inr u, j⟩ = δ u.val := by
        change blockIsometry c (Pi.orthonormalBasis (blockBasis B) ⟨.inr u, j⟩) = _
        rw [Pi.orthonormalBasis_apply]
        simpa only [blockBasis, equivBlocks_apply, blockWord] using
          blockIsometry_single_basis c (.inr u) j
      by_cases hu : u.val.val = []
      · have hv : u.val = emptyWord := Subtype.ext hu
        have hδe : Bc ⟨.inr u, j⟩ = e := by rw [hδ, hv]
        rw [hδe]
        simp [C, m, isEmpty, hu, hroot u hu, hp, inner_self_eq_norm_sq_to_K, he]
      · have hh : ⟪e, δ u.val⟫_ℂ = 0 :=
          (EuclideanSpace.basisFun _ ℂ).orthonormal.inner_eq_zero
            (fun heq ↦ hu (congrArg Subtype.val heq.symm))
        rw [hδ]
        by_cases hc : c = 1
        · simp only [C, m, isEmpty, hu, hc, ite_true, ite_false, Complex.ofReal_one, one_smul,
            sub_apply, one_apply_eq_self, hp, hh, zero_smul, sub_zero]
        · simp [C, m, isEmpty, hu, hc]
  have hμ : ∀ i, a * m i ≤ energy a lam i ∧ energy a lam i ≤ b * m i := by
    rintro ⟨u | u, j⟩
    · simpa [m, isEmpty, energy] using hl j
    · by_cases hu : u.val.val = [] <;> simp [m, isEmpty, energy, hu, hab]
  have hL (i) : generator a lam B c (Bc i) = (energy a lam i : ℂ) • Bc i :=
    Bc.diagonalCLM_apply_basis _ i
  change a • C ≤ generator a lam B c ∧ generator a lam B c ≤ b • C
  simp only [ContinuousLinearMap.le_def]
  constructor
  · refine Bc.isPositive_of_apply_eq_smul _ (fun i ↦ energy a lam i - a * m i)
      (fun i ↦ sub_nonneg.mpr (hμ i).1) (fun i ↦ ?_)
    simp only [sub_apply, smul_apply, ← Complex.real_smul, hL, heigen, smul_assoc,
      Complex.ofReal_sub, Complex.ofReal_mul, sub_smul]
  · refine Bc.isPositive_of_apply_eq_smul _ (fun i ↦ b * m i - energy a lam i)
      (fun i ↦ sub_nonneg.mpr (hμ i).2) (fun i ↦ ?_)
    simp only [sub_apply, smul_apply, ← Complex.real_smul, hL, heigen, smul_assoc,
      Complex.ofReal_sub, Complex.ofReal_mul, sub_smul]

/-- The word space with its two generators, return amplitude, and one-step length growth.
`module: alternating-register.exists_register` -/
theorem exists_generators (a b : ℝ) (hab : a ≤ b) (q n : ℕ) (hn : 1 ≤ n)
    (lam w : Fin (q + 1) → ℝ) (hl : ∀ i, a ≤ lam i ∧ lam i ≤ b)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    let E := EuclideanSpace ℂ (List.Bounded (Fin q) n)
    let φ := fun t : ℝ ↦ ∑ i, (w i : ℂ) * Complex.exp (Complex.I * t * lam i)
    ∃ (e : E) (K : ℕ → Submodule ℂ E) (L : Fin 2 → E →L[ℂ] E),
      ‖e‖ = 1 ∧ e ∈ K 0 ∧ (∀ r > 0, ∀ x ∈ K r, ⟪e, x⟫_ℂ = 0) ∧
      (∀ c, IsSelfAdjoint (L c)) ∧ L 1 e = 0 ∧
      (a • (1 : E →L[ℂ] E) ≤ L 0 ∧ L 0 ≤ b • (1 : E →L[ℂ] E)) ∧
      (let p := (ℂ ∙ e).starProjection
       a • (1 - p) ≤ L 1 ∧ L 1 ≤ b • (1 - p)) ∧
      (∀ t : ℝ, ⟪e, NormedSpace.exp ((Complex.I * t) • L 0) e⟫_ℂ = φ t) ∧
      (∀ c (t : ℝ) x, ‖NormedSpace.exp ((Complex.I * t) • L c) x‖ = ‖x‖) ∧
      ∀ (r : ℕ) (_hr : r < n) (t : ℝ) (x : E), x ∈ K r →
        let y := NormedSpace.exp ((Complex.I * t) • L ⟨r % 2, by omega⟩) x - φ t • x
        y ∈ K (r + 1) ∧ ‖y‖ ≤ ‖x‖ := by
  obtain ⟨B, hB⟩ := first_basis_with_weights w hw hw1
  let φ (t : ℝ) := ∑ i, (w i : ℂ) * Complex.exp (Complex.I * t * lam i)
  let e : H q n := δ emptyWord
  let K (r : ℕ) : Submodule ℂ (H q n) := layer r
  let L (c : Fin 2) : H q n →L[ℂ] H q n := generator a lam B c
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun _ ℂ).norm_eq_one _
  have heK : e ∈ K 0 := Submodule.subset_span ⟨emptyWord, rfl, rfl⟩
  have hU (c : Fin 2) (t : ℝ) (x : H q n) :
      ‖NormedSpace.exp ((Complex.I * t) • L c) x‖ = ‖x‖ := by
    change ‖NormedSpace.exp ((Complex.I * t) • generator a lam B c) x‖ = _
    rw [generator_evolution]
    exact (eigenbasis c B).norm_diagonalCLM _ (fun i ↦ phase_norm t (energy a lam i)) x
  refine ⟨e, K, L, he, heK, fun r hr x hx ↦ layer_orth (Nat.ne_of_lt hr) heK hx,
    fun c ↦ (eigenbasis c B).isSelfAdjoint_diagonalCLM _, ?_, ?_, ?_, ?_, hU, ?_⟩
  · let u : Singleton (Fin q) n 1 := ⟨emptyWord, by simp [emptyWord]⟩
    have hb : eigenbasis (n := n) 1 B ⟨.inr u, 0⟩ = e := by
      change blockIsometry 1 (Pi.orthonormalBasis (blockBasis B) ⟨.inr u, 0⟩) = _
      rw [Pi.orthonormalBasis_apply]
      simpa only [blockBasis, equivBlocks_apply, blockWord] using
        blockIsometry_single_basis 1 (.inr u) 0
    rw [← hb]
    exact ((eigenbasis (n := n) 1 B).diagonalCLM_apply_basis
      (fun i ↦ (energy a lam i : ℂ)) ⟨.inr u, 0⟩).trans (zero_smul _ _)
  · simpa using generator_bounds a b hab lam hl hn B (0 : Fin 2)
  · simpa only [ite_true, L, e] using generator_bounds a b hab lam hl hn B (1 : Fin 2)
  · intro t
    let u : Base (Fin q) n 0 := ⟨emptyWord, by simp [emptyWord, show 0 < n by omega]⟩
    change ⟪δ u.val, NormedSpace.exp ((Complex.I * t) • generator a lam B 0) (δ u.val)⟫_ℂ = _
    rw [base_evolution, ← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]
    rw [← show equivBlocks ⟨.inl u, 0⟩ = u.val by rw [equivBlocks_apply]; rfl]
    rw [blockIsometry_repr, PiLp.single_eq_same]
    exact hB _
  · intro r hr t x hx
    let c : Fin 2 := ⟨r % 2, by omega⟩
    let U := NormedSpace.exp ((Complex.I * t) • L c)
    let D : H q n →L[ℂ] H q n := U - φ t • 1
    change D x ∈ K (r + 1) ∧ ‖D x‖ ≤ ‖x‖
    have hmem : D x ∈ K (r + 1) := by
      suffices h : K r ≤ (K (r + 1)).comap (D : H q n →ₗ[ℂ] H q n) from h hx
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      have hu' : u.val.length = r := hu
      let v : Base (Fin q) n c := ⟨u, hu' ▸ hr, by simp [c, hu']⟩
      have hv := base_remainder a lam B φ (fun t ↦ hB _) v t
      change U (δ u) - φ t • δ u ∈ K (r + 1)
      simpa only [v, hu'] using hv
    refine ⟨hmem, ?_⟩
    have horth := layer_orth (show r + 1 ≠ r by omega) hmem
      ((K r).smul_mem (φ t) hx)
    have hsum : D x + φ t • x = U x := by simp [D]
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (D x) (φ t • x) horth
    rw [hsum, hU c t x] at hsq
    nlinarith [sq_nonneg ‖φ t • x‖, norm_nonneg (D x), norm_nonneg x]

end
end CftAnyons.AlternatingRegister
