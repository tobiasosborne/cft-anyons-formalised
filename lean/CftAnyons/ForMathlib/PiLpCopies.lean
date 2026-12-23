/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HilbertBasisSum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Finite Hilbert direct sums of copies of one space

Bases, isometries and unitary representations of a space `E` pass to the Hilbert direct sum
`PiLp 2 fun _ : ι ↦ E` of finitely many copies, component by component.

## Main results

* `HilbertBasis.exists_piLp`: the vectors `PiLp.single 2 i (b k)` are a Hilbert basis.
* `LinearIsometryEquiv.piLpWithLpProd`: an isometry of `E` onto `F ⊕ G`, applied in every component,
  as an isometry of the copies of `E` onto the copies of `F` plus the copies of `G`.
* `MonoidHom.unitaryPiLp`: a unitary representation, acting in every component.
* `Matrix.exists_monoidHom_orthogonalGroup_piLp`: the real orthogonal matrices act on the copies by
  unitaries that mix the components.
-/

@[expose] public section

variable {𝕜 ι : Type*} [Fintype ι]

/-- If `b` is a Hilbert basis of `E`, then the vectors with one component `b k` and the others zero
are a Hilbert basis of the Hilbert direct sum of finitely many copies of `E`. -/
theorem HilbertBasis.exists_piLp [RCLike 𝕜] {κ E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [DecidableEq ι] (b : HilbertBasis κ 𝕜 E) :
    ∃ d : HilbertBasis (κ × ι) 𝕜 (PiLp 2 fun _ : ι ↦ E),
      ∀ k i, d (k, i) = PiLp.single 2 i (b k) := by
  classical
  have := b.completeSpace
  have hs (i : ι) (y : E) (x : PiLp 2 fun _ : ι ↦ E) :
      inner 𝕜 (PiLp.single 2 i y) x = inner 𝕜 y (x i) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  let v (p : κ × ι) : PiLp 2 fun _ : ι ↦ E := PiLp.single 2 p.2 (b p.1)
  have hv : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, i⟩ ⟨l, j⟩
    rw [hs]
    by_cases h : i = j
    · subst h
      simp [v, orthonormal_iff_ite.mp b.orthonormal]
    · simp [v, h]
  obtain ⟨d, hd⟩ := hv.exists_hilbertBasis fun x hx ↦ PiLp.ext fun i ↦
    b.eq_zero_of_inner_eq_zero fun k ↦ (hs i (b k) x).symm.trans (hx (k, i))
  exact ⟨d, fun k i ↦ congrFun hd (k, i)⟩

namespace LinearIsometryEquiv

variable {E F G : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
  [SeminormedAddCommGroup F] [Module 𝕜 F] [SeminormedAddCommGroup G] [Module 𝕜 G]

/-- An isometry of `E` onto the Hilbert direct sum of `F` and `G`, applied in every component. It
maps the copies of `E` onto the copies of `F` plus the copies of `G`. -/
noncomputable def piLpWithLpProd (ι : Type*) [Fintype ι] (e : E ≃ₗᵢ[𝕜] WithLp 2 (F × G)) :
    (PiLp 2 fun _ : ι ↦ E) ≃ₗᵢ[𝕜]
      WithLp 2 ((PiLp 2 fun _ : ι ↦ F) × PiLp 2 fun _ : ι ↦ G) where
  toFun x := .toLp 2 (.toLp 2 fun i ↦ (e (x i)).fst, .toLp 2 fun i ↦ (e (x i)).snd)
  invFun y := .toLp 2 fun i ↦ e.symm (.toLp 2 (y.fst i, y.snd i))
  map_add' x y := WithLp.ofLp_injective 2 <|
    Prod.ext (PiLp.ext fun i ↦ by simp) (PiLp.ext fun i ↦ by simp)
  map_smul' c x := WithLp.ofLp_injective 2 <|
    Prod.ext (PiLp.ext fun i ↦ by simp) (PiLp.ext fun i ↦ by simp)
  left_inv x := by ext i; exact e.symm_apply_apply (x i)
  right_inv y := WithLp.ofLp_injective 2 <|
    Prod.ext (PiLp.ext fun i ↦ by simp) (PiLp.ext fun i ↦ by simp)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖WithLp.toLp 2 (WithLp.toLp 2 fun i ↦ (e (x i)).fst,
      WithLp.toLp 2 fun i ↦ (e (x i)).snd)‖ ^ 2 = _
    simp only [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← e.norm_map (x i), WithLp.prod_norm_sq_eq_of_L2]
      rfl

/-- The first component of the isometry onto two families of copies. -/
@[simp]
theorem piLpWithLpProd_apply_fst (e : E ≃ₗᵢ[𝕜] WithLp 2 (F × G)) (x : PiLp 2 fun _ : ι ↦ E)
    (i : ι) : (piLpWithLpProd ι e x).fst i = (e (x i)).fst :=
  rfl

/-- The second component of the isometry onto two families of copies. -/
@[simp]
theorem piLpWithLpProd_apply_snd (e : E ≃ₗᵢ[𝕜] WithLp 2 (F × G)) (x : PiLp 2 fun _ : ι ↦ E)
    (i : ι) : (piLpWithLpProd ι e x).snd i = (e (x i)).snd :=
  rfl

end LinearIsometryEquiv

namespace MonoidHom

variable {G E : Type*} [Monoid G] [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- A unitary representation on `E`, acting in every component of the Hilbert direct sum of finitely
many copies of `E`. -/
noncomputable def unitaryPiLp (ι : Type*) [Fintype ι] (u : G →* unitary (E →L[𝕜] E)) :
    G →* unitary ((PiLp 2 fun _ : ι ↦ E) →L[𝕜] PiLp 2 fun _ : ι ↦ E) where
  toFun g := Unitary.linearIsometryEquiv.symm <|
    LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ Unitary.linearIsometryEquiv (u g)
  map_one' := by ext x i; simp
  map_mul' g h := by ext x i; simp

/-- The components of the representation on the copies of `E`. -/
@[simp]
theorem unitaryPiLp_apply (u : G →* unitary (E →L[𝕜] E)) (g : G) (x : PiLp 2 fun _ : ι ↦ E)
    (i : ι) : (u.unitaryPiLp ι g : (PiLp 2 fun _ : ι ↦ E) →L[𝕜] PiLp 2 fun _ : ι ↦ E) x i =
      (u g : E →L[𝕜] E) (x i) :=
  rfl

end MonoidHom

/-- The real orthogonal matrices act by unitaries on the Hilbert direct sum of finitely many copies
of `E`: the component of `M x` at `i` is `∑ k, M i k • x k`. -/
theorem Matrix.exists_monoidHom_orthogonalGroup_piLp (𝕜 ι E : Type*) [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    ∃ r : Matrix.orthogonalGroup ι ℝ →*
        unitary ((PiLp 2 fun _ : ι ↦ E) →L[𝕜] PiLp 2 fun _ : ι ↦ E),
      ∀ M x i, (r M : (PiLp 2 fun _ : ι ↦ E) →L[𝕜] PiLp 2 fun _ : ι ↦ E) x i =
        ∑ k, (M.val i k : 𝕜) • x k := by
  let T (M : Matrix ι ι ℝ) : (PiLp 2 fun _ : ι ↦ E) →L[𝕜] PiLp 2 fun _ : ι ↦ E :=
    (PiLp.continuousLinearEquiv 2 𝕜 fun _ : ι ↦ E).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i ↦ ∑ k, (M i k : 𝕜) • PiLp.proj 2 (fun _ : ι ↦ E) k
  have hT (M : Matrix ι ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) (i : ι) :
      T M x i = ∑ k, (M i k : 𝕜) • x k := by
    simp [T]
  have hmul (M N : Matrix ι ι ℝ) : T (M * N) = T M * T N := by
    refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
    simp only [mul_apply_eq_comp, hT, Matrix.mul_apply, map_sum, map_mul,
      Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  have hone : T 1 = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
    simp [hT, Matrix.one_apply, apply_ite, ite_smul]
  have hstar (M : Matrix ι ι ℝ) : star (T M) = T (star M) := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
    simp only [PiLp.inner_apply, hT, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Matrix.star_apply, star_trivial, RCLike.conj_ofReal]
    exact Finset.sum_comm
  refine ⟨{
    toFun M := ⟨T M, Unitary.mem_iff.mpr ⟨?_, ?_⟩⟩
    map_one' := Subtype.ext hone
    map_mul' M N := Subtype.ext (hmul M N) }, fun M ↦ hT M⟩
  · rw [hstar, ← hmul, Matrix.UnitaryGroup.star_mul_self, hone]
  · rw [hstar, ← hmul, Matrix.mem_unitaryGroup_iff.mp M.2, hone]
