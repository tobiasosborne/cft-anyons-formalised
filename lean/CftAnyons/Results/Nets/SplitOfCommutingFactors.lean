/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import CftAnyons.ForMathlib.CyclicIntertwiner
import CftAnyons.ForMathlib.InvariantClosureProjection
import CftAnyons.ForMathlib.LpPointwiseOperator
import CftAnyons.Results.Nets.VectorStateTransport

/-! # Two commuting factors with a normal product functional are spatially split

The pairs `(a, b)` in `M × N` form a monoid with involution. It acts on `H` by `a b`, on `H ⊗̂ H` by
`a ⊗ b` and on the square-integrable functions with values in `H ⊗̂ H` pointwise. We construct an
isometric intertwiner in each direction between the first two and use that two representations that
embed into each other are equivalent. Both intertwiners come from vectors that
`exists_inner_apply_eq_of_mem_closure` gives. That `M` and `N` are factors enters once: the
translates of the range of the first isometry by the commutants span `H ⊗̂ H`. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensor (tmul)
open MeasureTheory ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M N : VonNeumannAlgebra H} {Ω : H}

/-! ### The two representations of the pairs -/

/-- Pairs `(a, b)` act on `H` by the product `a b`. -/
private noncomputable def mulRep (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b) :
    M × N →⋆* (H →L[ℂ] H) where
  toFun s := (s.1 : H →L[ℂ] H) * s.2
  map_one' := mul_one 1
  map_mul' s t := by
    rw [Prod.fst_mul, Prod.snd_mul, MulMemClass.coe_mul, MulMemClass.coe_mul]
    exact (hMN _ t.1.2 _ s.2.2).mul_mul_mul_comm _ _
  map_star' s := by
    change star (s.1 : H →L[ℂ] H) * star (s.2 : H →L[ℂ] H) = star ((s.1 : H →L[ℂ] H) * s.2)
    rw [star_mul]
    exact hMN _ (star_mem s.1.2) _ (star_mem s.2.2)

variable (M N) in
/-- Pairs `(a, b)` act on `H ⊗̂ H` by `a ⊗ b`. -/
private noncomputable def tensorRep : M × N →⋆* (H ⊗̂ H →L[ℂ] H ⊗̂ H) where
  toFun s := HilbertTensor.map s.1 s.2
  map_one' := HilbertTensor.map_one
  map_mul' s t := by
    rw [Prod.fst_mul, Prod.snd_mul, MulMemClass.coe_mul, MulMemClass.coe_mul]
    exact HilbertTensor.map_comp _ _ _ _
  map_star' s := by
    rw [Prod.fst_star, Prod.snd_star, StarMemClass.coe_star, StarMemClass.coe_star,
      HilbertTensor.star_map]

private theorem mulRep_apply (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b) (s : M × N) (x : H) :
    mulRep hMN s x = (s.1 : H →L[ℂ] H) ((s.2 : H →L[ℂ] H) x) := rfl

private theorem tensorRep_apply (s : M × N) : tensorRep M N s = HilbertTensor.map s.1 s.2 := rfl

/-- Tensor products of elements of the commutants commute with the action on `H ⊗̂ H`. -/
private theorem map_comp_tensorRep {m n : H →L[ℂ] H} (hm : m ∈ M.commutant) (hn : n ∈ N.commutant)
    (s : M × N) :
    HilbertTensor.map m n ∘L tensorRep M N s = tensorRep M N s ∘L HilbertTensor.map m n := by
  rw [tensorRep_apply, ← HilbertTensor.map_comp, ← HilbertTensor.map_comp]
  congr 1
  · exact (VonNeumannAlgebra.mem_commutant_iff.mp hm _ s.1.2).symm
  · exact (VonNeumannAlgebra.mem_commutant_iff.mp hn _ s.2.2).symm

omit [CompleteSpace H] in
/-- A closed subspace of `H ⊗̂ H` that contains the elementary tensors of two dense sets is the
whole space. -/
private theorem mem_of_forall_tmul_mem {A B : Set H} (hA : Dense A) (hB : Dense B)
    {P : Submodule ℂ (H ⊗̂ H)} (hP : IsClosed (P : Set (H ⊗̂ H)))
    (h : ∀ x ∈ A, ∀ y ∈ B, tmul x y ∈ P) (z : H ⊗̂ H) : z ∈ P := by
  have h' := tmul.bilinear_mem_of_dense_span (hA.mono Submodule.subset_span)
    (hB.mono Submodule.subset_span) hP h
  refine closure_minimal (Submodule.span_le.mpr ?_) hP (HilbertTensor.dense_span_tmul z)
  rintro _ ⟨x, y, rfl⟩
  exact h' x y

/-! ### Images of a vector under bounded intertwiners -/

section intertwiners

variable {S K L : Type*} [Monoid S] [StarMul S]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The images of `η` under all bounded intertwiners form a subspace. -/
private def intertwinerImage (ρ : S →⋆* (K →L[ℂ] K)) (σ : S →⋆* (L →L[ℂ] L)) (η : K) :
    Submodule ℂ L where
  carrier := {y | ∃ C : K →L[ℂ] L, (∀ s, C ∘L ρ s = σ s ∘L C) ∧ C η = y}
  zero_mem' := ⟨0, fun s ↦ by simp, rfl⟩
  add_mem' := by
    rintro _ _ ⟨C, hC, rfl⟩ ⟨C', hC', rfl⟩
    exact ⟨C + C', fun s ↦ by rw [add_comp, comp_add, hC, hC'], rfl⟩
  smul_mem' := by
    rintro z _ ⟨C, hC, rfl⟩
    exact ⟨z • C, fun s ↦ by rw [smul_comp, comp_smul, hC], rfl⟩

/-- If the matrix coefficients of `Ω` are the symmetrised ones of `χ₁` and `χ₂`, then a bounded
intertwiner maps `χ₁ + χ₂` to `Ω`. -/
private theorem exists_intertwiner_of_inner_eq_add (ρ : S →⋆* (K →L[ℂ] K))
    (σ : S →⋆* (L →L[ℂ] L)) {ω : K} {χ₁ χ₂ : L}
    (h : ∀ s, inner ℂ ω (ρ s ω) = inner ℂ χ₁ (σ s χ₂) + inner ℂ χ₂ (σ s χ₁)) :
    ∃ D : L →L[ℂ] K, (∀ s, D ∘L σ s = ρ s ∘L D) ∧ D (χ₁ + χ₂) = ω := by
  refine StarMonoidHom.exists_intertwiner_of_norm_le σ ρ fun c ↦ ?_
  let f (χ : L) := Finsupp.linearCombination ℂ (fun s ↦ σ s χ) c
  have hadd : f (χ₁ + χ₂) = f χ₁ + f χ₂ := by
    simp [f, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  have hinner := StarMonoidHom.inner_linearCombination ρ ω ω c
  simp only [h, mul_add, Finset.sum_add_distrib, ← StarMonoidHom.inner_linearCombination]
    at hinner
  have hsq := congrArg RCLike.re hinner
  rw [inner_self_eq_norm_sq, map_add, inner_re_symm (f χ₂)] at hsq
  change _ ≤ ‖f (χ₁ + χ₂)‖
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hadd, norm_add_sq (𝕜 := ℂ)]
  linarith [sq_nonneg ‖f χ₁‖, sq_nonneg ‖f χ₂‖]

end intertwiners

/-! ### The isometry into the tensor product -/

/-- An isometry `V : H → H ⊗̂ H` with `V a b = (a ⊗ b) V`. -/
private theorem exists_isometry_tensor (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b)
    (hΩM : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M : Set (H →L[ℂ] H))))
    (hΩM' : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M.commutant : Set (H →L[ℂ] H))))
    (hΩN' : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (N.commutant : Set (H →L[ℂ] H))))
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {χ₁ χ₂ : Lp (H ⊗̂ H) 2 μ}
    (hχ : ∀ s, inner ℂ Ω (mulRep hMN s Ω) = inner ℂ χ₁ ((tensorRep M N).compLpL μ s χ₂) +
      inner ℂ χ₂ ((tensorRep M N).compLpL μ s χ₁)) :
    ∃ V : H →ₗᵢ[ℂ] H ⊗̂ H, ∀ s x, V (mulRep hMN s x) = tensorRep M N s (V x) := by
  obtain ⟨D, hD, hDχ⟩ := exists_intertwiner_of_inner_eq_add _ _ hχ
  -- the images of `Ω ⊗ Ω` under intertwiners are dense in `L²`
  let P := (intertwinerImage (tensorRep M N) ((tensorRep M N).compLpL μ)
    (tmul Ω Ω)).topologicalClosure
  have hP (f : Lp (H ⊗̂ H) 2 μ) : f ∈ P := by
    refine Lp.mem_of_forall_smulConstL_mem ℂ (by simp)
      (Submodule.isClosed_topologicalClosure _) (fun u ↦ ?_) f
    refine mem_of_forall_tmul_mem hΩM' hΩN' (P := P.comap (Lp.smulConstL (H ⊗̂ H) u).toLinearMap)
      ((Submodule.isClosed_topologicalClosure _).preimage (Lp.smulConstL (H ⊗̂ H) u).continuous) ?_
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    refine subset_closure ⟨Lp.smulConstL (H ⊗̂ H) u ∘L HilbertTensor.map m n, fun s ↦ ?_, by simp⟩
    rw [comp_assoc, map_comp_tensorRep hm hn, ← comp_assoc, ← Lp.compLpL_comp_smulConstL,
      comp_assoc]
    rfl
  have hΩ : D (χ₁ + χ₂) ∈ closure {y | ∃ C : H ⊗̂ H →L[ℂ] H,
      (∀ s, C ∘L tensorRep M N s = mulRep hMN s ∘L C) ∧ C (tmul Ω Ω) = y} := by
    refine map_mem_closure D.continuous (hP (χ₁ + χ₂)) ?_
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨D ∘L C, fun s ↦ by rw [comp_assoc, hC, ← comp_assoc, hD, comp_assoc], rfl⟩
  rw [hDχ] at hΩ
  obtain ⟨ξ, hξ⟩ := exists_inner_apply_eq_of_mem_closure _ _ hΩ
  have hcyc : Dense (Submodule.span ℂ (Set.range fun s ↦ mulRep hMN s Ω) : Set H) := by
    refine hΩM.mono ?_
    rintro _ ⟨a, ha, rfl⟩
    exact Submodule.subset_span ⟨(⟨a, ha⟩, 1), rfl⟩
  obtain ⟨V, hV, -⟩ := StarMonoidHom.exists_isometry_of_inner_eq _ (tensorRep M N) hcyc hξ
  exact ⟨V, hV⟩

/-! ### The translates of the range span the tensor product -/

/-- A slice of an operator that commutes with the actions of a factor and of its commutant is a
scalar. -/
private theorem exists_adjoint_comp_eq_smul (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • 1)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : (H →L[ℂ] H) → E →L[ℂ] E) (hT : ∀ c, adjoint (T c) = T (adjoint c)) {J J' : H →L[ℂ] E}
    (hJ : ∀ c, T c ∘L J = J ∘L c) (hJ' : ∀ c, T c ∘L J' = J' ∘L c) {Q : E →L[ℂ] E}
    (hQ : ∀ c ∈ M, Q ∘L T c = T c ∘L Q) (hQ' : ∀ c ∈ M.commutant, Q ∘L T c = T c ∘L Q) :
    ∃ β : ℂ, adjoint J ∘L Q ∘L J' = β • 1 := by
  have hJa (c : H →L[ℂ] H) : adjoint J ∘L T c = c ∘L adjoint J := by
    have := congrArg adjoint (hJ (adjoint c))
    rwa [adjoint_comp, adjoint_comp, hT, adjoint_adjoint] at this
  have key {c : H →L[ℂ] H} (hc : Q ∘L T c = T c ∘L Q) :
      c * (adjoint J ∘L Q ∘L J') = (adjoint J ∘L Q ∘L J') * c := by
    change c ∘L adjoint J ∘L Q ∘L J' = (adjoint J ∘L Q ∘L J') ∘L c
    rw [← comp_assoc, ← hJa, comp_assoc, ← comp_assoc _ Q, ← hc, comp_assoc, hJ', comp_assoc,
      comp_assoc]
  refine hM _ ?_ (VonNeumannAlgebra.mem_commutant_iff.mpr fun c hc ↦ key (hQ c hc))
  rw [← M.commutant_commutant]
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun c hc ↦ key (hQ' c hc)

/-- For commuting factors the translates of the range of an intertwining isometry by the operators
`m ⊗ n`, with `m` and `n` in the commutants, span a dense subspace of `H ⊗̂ H`. -/
private theorem mem_closure_span_translates (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • 1)
    (hN : ∀ z ∈ N, z ∈ N.commutant → ∃ c : ℂ, z = c • 1) (V : H →ₗᵢ[ℂ] H ⊗̂ H)
    (hV : ∀ s x, V (mulRep hMN s x) = tensorRep M N s (V x)) (z : H ⊗̂ H) :
    z ∈ (Submodule.span ℂ {z | ∃ m ∈ M.commutant, ∃ n ∈ N.commutant, ∃ x,
      HilbertTensor.map m n (V x) = z}).topologicalClosure := by
  set G : Set (H ⊗̂ H) := {z | ∃ m ∈ M.commutant, ∃ n ∈ N.commutant, ∃ x,
    HilbertTensor.map m n (V x) = z}
  set Z := (Submodule.span ℂ G).topologicalClosure
  let Q := Z.starProjection
  have hmaps {T : H ⊗̂ H →L[ℂ] H ⊗̂ H} (h : ∀ v ∈ G, T v ∈ G) :
      ∀ v ∈ Submodule.span ℂ G, T v ∈ Submodule.span ℂ G := fun v hv ↦
    (Submodule.span_le.mpr fun w hw ↦ Submodule.subset_span (h w hw) :
      Submodule.span ℂ G ≤ (Submodule.span ℂ G).comap T.toLinearMap) hv
  have hcomm {T : H ⊗̂ H →L[ℂ] H ⊗̂ H} (h : ∀ v ∈ G, T v ∈ G) (h' : ∀ v ∈ G, adjoint T v ∈ G) :
      Q ∘L T = T ∘L Q := ContinuousLinearMap.ext fun v ↦
    Submodule.starProjection_topologicalClosure_apply_comm (hmaps h) (hmaps h') v
  -- the four algebras map the translates into themselves
  have hrep (s : M × N) : ∀ v ∈ G, tensorRep M N s v ∈ G := by
    rintro _ ⟨m, hm, n, hn, x, rfl⟩
    refine ⟨m, hm, n, hn, mulRep hMN s x, ?_⟩
    rw [hV]
    exact DFunLike.congr_fun (map_comp_tensorRep hm hn s) (V x)
  have hcmt {m n : H →L[ℂ] H} (hm : m ∈ M.commutant) (hn : n ∈ N.commutant) :
      ∀ v ∈ G, HilbertTensor.map m n v ∈ G := by
    rintro _ ⟨m', hm', n', hn', x, rfl⟩
    exact ⟨m * m', mul_mem hm hm', n * n', mul_mem hn hn', x,
      DFunLike.congr_fun (HilbertTensor.map_comp m' n' m n) (V x)⟩
  have hrepQ (s : M × N) : Q ∘L tensorRep M N s = tensorRep M N s ∘L Q :=
    hcomm (hrep s) (by rw [← star_eq_adjoint, ← map_star]; exact hrep _)
  have hcmtQ {m n : H →L[ℂ] H} (hm : m ∈ M.commutant) (hn : n ∈ N.commutant) :
      Q ∘L HilbertTensor.map m n = HilbertTensor.map m n ∘L Q :=
    hcomm (hcmt hm hn) (by
      rw [HilbertTensor.adjoint_map]
      exact hcmt (star_mem (S := VonNeumannAlgebra H) hm) (star_mem (S := VonNeumannAlgebra H) hn))
  -- so both kinds of slices of the projection are scalars
  have hβ (y y' : H) : ∃ β : ℂ, ∀ x x',
      inner ℂ (tmul x y) (Q (tmul x' y')) = β * inner ℂ x x' := by
    obtain ⟨β, hβ⟩ := exists_adjoint_comp_eq_smul hM (fun c ↦ HilbertTensor.map c 1)
      (fun c ↦ by rw [HilbertTensor.adjoint_map, ← star_eq_adjoint (1 : H →L[ℂ] H), star_one])
      (J := tmul.flip y) (J' := tmul.flip y') (fun c ↦ by ext; simp) (fun c ↦ by ext; simp)
      (fun c hc ↦ hrepQ (⟨c, hc⟩, 1)) (fun c hc ↦ hcmtQ hc (one_mem _))
    refine ⟨β, fun x x' ↦ ?_⟩
    have := congrArg (inner ℂ x) (DFunLike.congr_fun hβ x')
    simpa [adjoint_inner_right, inner_smul_right] using this
  have hγ (x x' : H) : ∃ γ : ℂ, ∀ y y',
      inner ℂ (tmul x y) (Q (tmul x' y')) = γ * inner ℂ y y' := by
    obtain ⟨γ, hγ⟩ := exists_adjoint_comp_eq_smul hN (fun c ↦ HilbertTensor.map 1 c)
      (fun c ↦ by rw [HilbertTensor.adjoint_map, ← star_eq_adjoint (1 : H →L[ℂ] H), star_one])
      (J := tmul x) (J' := tmul x') (fun c ↦ by ext; simp) (fun c ↦ by ext; simp)
      (fun c hc ↦ hrepQ (1, ⟨c, hc⟩)) (fun c hc ↦ hcmtQ (one_mem _) hc)
    refine ⟨γ, fun y y' ↦ ?_⟩
    have := congrArg (inner ℂ y) (DFunLike.congr_fun hγ y')
    simpa [adjoint_inner_right, inner_smul_right] using this
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine mem_of_forall_tmul_mem dense_univ dense_univ (Submodule.isClosed_topologicalClosure _)
      (fun x _ y _ ↦ ?_) z
    rw [Subsingleton.elim x 0, map_zero, zero_apply]
    exact zero_mem _
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have hee : inner ℂ e e = (1 : ℂ) := by simp [inner_self_eq_norm_sq_to_K, he]
  obtain ⟨q, hq⟩ := hγ e e
  have hQ : Q = q • 1 := by
    refine HilbertTensor.ext_tmul fun x' y' ↦ HilbertTensor.ext_inner_left fun x y ↦ ?_
    obtain ⟨β, hβ⟩ := hβ y y'
    have h := hβ e e
    rw [hq, hee, mul_one] at h
    rw [hβ, ← h, smul_apply, one_apply_eq_self, inner_smul_right, HilbertTensor.inner_tmul]
    ring
  have hVe : Q (V e) = V e := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨1, one_mem _, 1, one_mem _, e, by rw [HilbertTensor.map_one, one_apply_eq_self]⟩))
  have hVe₀ : V e ≠ 0 := norm_ne_zero_iff.mp (by simp [he])
  have hq₁ : q = 1 := by
    rw [hQ, smul_apply, one_apply_eq_self] at hVe
    exact smul_left_injective ℂ hVe₀ (by simpa using hVe)
  refine Submodule.starProjection_eq_self_iff.mp ?_
  change Q z = z
  rw [hQ, hq₁, one_smul, one_apply_eq_self]

/-! ### The isometry out of the tensor product -/

/-- An isometry `V' : H ⊗̂ H → H` with `V' (a ⊗ b) = a b V'`. -/
private theorem exists_isometry_of_tensor (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • 1)
    (hN : ∀ z ∈ N, z ∈ N.commutant → ∃ c : ℂ, z = c • 1)
    (hΩM : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M : Set (H →L[ℂ] H))))
    (hΩN : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (N : Set (H →L[ℂ] H))))
    (hΩMN : Dense ((fun T : H →L[ℂ] H ↦ T Ω) ''
      ((M.commutant : Set (H →L[ℂ] H)) ∩ (N.commutant : Set (H →L[ℂ] H)))))
    (V : H →ₗᵢ[ℂ] H ⊗̂ H) (hV : ∀ s x, V (mulRep hMN s x) = tensorRep M N s (V x)) :
    ∃ V' : H ⊗̂ H →ₗᵢ[ℂ] H, ∀ s y, V' (tensorRep M N s y) = mulRep hMN s (V' y) := by
  let P := (intertwinerImage (mulRep hMN) (tensorRep M N) Ω).topologicalClosure
  have hP : tmul Ω Ω ∈ P := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
      (mem_closure_span_translates hMN hM hN V hV (tmul Ω Ω))
    rintro _ ⟨m, hm, n, hn, x, rfl⟩
    refine (HilbertTensor.map m n ∘L V.toContinuousLinearMap).mapsTo_of_dense_span
      (hΩMN.mono Submodule.subset_span) (Submodule.isClosed_topologicalClosure _) ?_ x
    rintro _ ⟨d, ⟨hdM, hdN⟩, rfl⟩
    refine subset_closure ⟨HilbertTensor.map m n ∘L V.toContinuousLinearMap ∘L d,
      fun s ↦ ContinuousLinearMap.ext fun y ↦ ?_, rfl⟩
    have hd : d (mulRep hMN s y) = mulRep hMN s (d y) := by
      have h₁ := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hdM _ s.1.2)
      have h₂ := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hdN _ s.2.2)
      rw [mulRep_apply, mulRep_apply]
      exact (h₁ _).symm.trans (congrArg _ (h₂ y).symm)
    change HilbertTensor.map m n (V (d (mulRep hMN s y))) =
      tensorRep M N s (HilbertTensor.map m n (V (d y)))
    rw [hd, hV]
    exact DFunLike.congr_fun (map_comp_tensorRep hm hn s) (V (d y))
  obtain ⟨ξ, hξ⟩ := exists_inner_apply_eq_of_mem_closure _ _ hP
  have hcyc : Dense (Submodule.span ℂ (Set.range fun s ↦ tensorRep M N s (tmul Ω Ω)) :
      Set (H ⊗̂ H)) := by
    refine fun z ↦ mem_of_forall_tmul_mem hΩM hΩN (Submodule.isClosed_topologicalClosure
      (Submodule.span ℂ (Set.range fun s ↦ tensorRep M N s (tmul Ω Ω)))) ?_ z
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨(⟨a, ha⟩, ⟨b, hb⟩), HilbertTensor.map_tmul a b Ω Ω⟩)
  obtain ⟨V', hV', -⟩ := StarMonoidHom.exists_isometry_of_inner_eq _ (mulRep hMN) hcyc hξ
  exact ⟨V', hV'⟩

/-- Let `M` and `N` be commuting factors and `Ω` a vector that is cyclic for both and for the common
commutant. If `⟪Ω, a b Ω⟫` is given by two square-integrable functions with values
in `H ⊗̂ H`, on which `a ⊗ b` acts pointwise, then a unitary carries all `a b` to `a ⊗ b`.
`module: split-of-commuting-factors.main` -/
theorem exists_equiv_tensor_of_factors {M N : VonNeumannAlgebra H} {Ω : H}
    (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b)
    (hM : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • 1)
    (hN : ∀ z ∈ N, z ∈ N.commutant → ∃ c : ℂ, z = c • 1)
    (hΩM : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M : Set (H →L[ℂ] H))))
    (hΩN : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (N : Set (H →L[ℂ] H))))
    (hΩMN : Dense ((fun T : H →L[ℂ] H ↦ T Ω) ''
      ((M.commutant : Set (H →L[ℂ] H)) ∩ (N.commutant : Set (H →L[ℂ] H)))))
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (χ₁ χ₂ : Lp (H ⊗̂ H) 2 μ)
    (hχ : ∀ a ∈ M, ∀ b ∈ N, inner ℂ Ω (a (b Ω)) =
      inner ℂ χ₁ ((HilbertTensor.map a b).compLpL 2 μ χ₂) +
        inner ℂ χ₂ ((HilbertTensor.map a b).compLpL 2 μ χ₁)) :
    ∃ W : H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ a ∈ M, ∀ b ∈ N,
      W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b := by
  obtain ⟨V, hV⟩ := exists_isometry_tensor hMN hΩM
    (hΩMN.mono (Set.image_mono Set.inter_subset_left))
    (hΩMN.mono (Set.image_mono Set.inter_subset_right)) (χ₁ := χ₁) (χ₂ := χ₂)
    fun s ↦ hχ _ s.1.2 _ s.2.2
  obtain ⟨V', hV'⟩ := exists_isometry_of_tensor hMN hM hN hΩM hΩN hΩMN V hV
  obtain ⟨W, hW⟩ := exists_equiv_of_isometries _ _ V hV V' hV'
  refine ⟨W, fun a ha b hb ↦ ContinuousLinearMap.ext fun z ↦ ?_⟩
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  exact (hW (⟨a, ha⟩, ⟨b, hb⟩) (W.symm z)).trans (by rw [W.apply_symm_apply, tensorRep_apply])

end CftAnyons
