/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.IsometryStrongContinuity
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Rules of a Fock representation

Let `(c, Ω)` be a Fock representation of `h` on `F`, with annihilation operators `a(f)` and
creation operators `a*(f)`. The main tool is `IsFockRep.eq_top_of_forall_mem`: a closed subspace
that contains the vacuum and is invariant under the field is everything. The words
`(l.map (fieldCreation c)).prod Ω = a*(f₁) ⋯ a*(fₘ) Ω` of lists `l` in `h` span a dense subspace.

## Main results

* `CftAnyons.IsFockRep.anticomm`, `norm_apply`, `inner_apply`: the relations.
* `CftAnyons.IsFockRep.eq_smul_one`: the field is irreducible.
* `CftAnyons.IsFockRep.existsUnique_equiv`: second quantisation of a unitary `h ≃ h₂`, which for the
  identity is the uniqueness of the Fock representation.
* `CftAnyons.IsFockRep.exists_unitary`: second quantisation is a strongly continuous homomorphism.
* `CftAnyons.IsFockRep.exists_isEvenPart`, `exists_parity`, `mem_range_iff`: even part and parity.
* `CftAnyons.IsFockRep.exists_occupation_basis`: the occupation basis of a Hilbert basis of `h`.
-/

@[expose] public section

open Complex ContinuousLinearMap Submodule

namespace CftAnyons

namespace IsFockRep

universe u

variable {h h₂ F F₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
  {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)

include hc

/-! ### Relations -/

/-- The canonical anticommutation relations of the field.
`module: fock-representation-rules.anticommutator` -/
theorem anticomm (f g : h) :
    c f * c g + c g * c f = ((2 * (inner ℂ f g).re : ℝ) : ℂ) • 1 :=
  field_anticomm hc.mul_self f g

/-- The field operator of `f` has norm `‖f‖`. `module: fock-representation-rules.norm` -/
theorem norm_apply (f : h) : ‖c f‖ = ‖f‖ := by
  refine (norm_field_le hc.isSelfAdjoint hc.mul_self f).antisymm ?_
  simpa [norm_field_apply hc.isSelfAdjoint hc.mul_self, hc.norm_vacuum] using (c f).le_opNorm Ω

/-- The annihilation operators map the vacuum to zero. `db: fock-representation` -/
theorem fieldAnnihilation_vacuum (f : h) : fieldAnnihilation c f Ω = 0 := by
  rw [fieldAnnihilation, smul_apply, add_apply, smul_apply, hc.annihilate, smul_zero]

/-- On the vacuum the field is the creation operator. `db: fock-representation` -/
theorem fieldCreation_vacuum (f : h) : fieldCreation c f Ω = c f Ω := by
  rw [← fieldAnnihilation_add_fieldCreation c f, add_apply, hc.fieldAnnihilation_vacuum, zero_add]

/-- A creation operator moves to the other side of the inner product as an annihilation operator.
`db: field-creation` -/
theorem inner_fieldCreation_left (f : h) (x y : F) :
    inner ℂ (fieldCreation c f x) y = inner ℂ x (fieldAnnihilation c f y) := by
  rw [← adjoint_fieldCreation hc.isSelfAdjoint, adjoint_inner_right]

/-- An annihilation operator moves past a creation operator. With `x` a word in creation operators
this computes the action of `a(f)` on words. `db: field-annihilation` -/
theorem fieldAnnihilation_fieldCreation_apply (f g : h) (x : F) :
    fieldAnnihilation c f (fieldCreation c g x) =
      (inner ℂ f g : ℂ) • x - fieldCreation c g (fieldAnnihilation c f x) :=
  eq_sub_of_add_eq
    (DFunLike.congr_fun (fieldAnnihilation_mul_fieldCreation_add hc.mul_self f g) x)

/-- The one-particle vectors `c f Ω` have the inner products of `h`.
`module: fock-representation-rules.inner` -/
theorem inner_apply (f g : h) : inner ℂ (c f Ω) (c g Ω) = inner ℂ f g := by
  rw [← hc.fieldCreation_vacuum, ← hc.fieldCreation_vacuum, hc.inner_fieldCreation_left,
    hc.fieldAnnihilation_fieldCreation_apply, hc.fieldAnnihilation_vacuum, map_zero, sub_zero,
    inner_smul_right, inner_self_eq_norm_sq_to_K, hc.norm_vacuum]
  simp

/-! ### Cyclicity -/

/-- A closed subspace that contains the vacuum and is invariant under all field operators is the
whole space. `db: fock-representation` -/
theorem eq_top_of_forall_mem {K : Submodule ℂ F} (hK : IsClosed (K : Set F)) (hΩ : Ω ∈ K)
    (hcK : ∀ f, ∀ x ∈ K, c f x ∈ K) : K = ⊤ := by
  have hA : ∀ T ∈ Algebra.adjoin ℂ (Set.range c), ∀ x ∈ K, T x ∈ K := fun T hT ↦ by
    induction hT using Algebra.adjoin_induction with
    | mem T hT => obtain ⟨f, rfl⟩ := hT; exact hcK f
    | algebraMap z =>
      exact fun x hx ↦ by simpa [Algebra.algebraMap_eq_smul_one] using K.smul_mem z hx
    | add S T _ _ hS hT => exact fun x hx ↦ K.add_mem (hS x hx) (hT x hx)
    | mul S T _ _ hS hT => exact fun x hx ↦ hS _ (hT x hx)
  refine eq_top_iff.mpr fun x _ ↦ closure_minimal ?_ hK (hc.cyclic x)
  rintro _ ⟨T, hT, rfl⟩
  exact hA T hT Ω hΩ

/-- A subspace that contains the vacuum and is invariant under all field operators is dense.
`db: fock-representation` -/
theorem dense_of_forall_mem {W : Submodule ℂ F} (hΩ : Ω ∈ W) (hcW : ∀ f, ∀ x ∈ W, c f x ∈ W) :
    Dense (W : Set F) := by
  rw [dense_iff_topologicalClosure_eq_top]
  exact hc.eq_top_of_forall_mem W.isClosed_topologicalClosure (W.le_topologicalClosure hΩ)
    fun f x hx ↦ map_mem_closure (c f).continuous hx (hcW f)

/-- Two operators that agree on the vacuum and that both intertwine the field with the same map are
equal. `db: fock-representation` -/
theorem ext_of_intertwine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {V W : F →L[ℂ] E} (hΩ : V Ω = W Ω) (C : h → E → E) (hV : ∀ f x, V (c f x) = C f (V x))
    (hW : ∀ f x, W (c f x) = C f (W x)) : V = W := by
  have hK := hc.eq_top_of_forall_mem (K := LinearMap.eqLocus V.toLinearMap W.toLinearMap)
    (isClosed_eq V.continuous W.continuous) hΩ fun f x (hx : V x = W x) ↦
      show V (c f x) = W (c f x) by rw [hV, hW, hx]
  exact ContinuousLinearMap.ext fun x ↦ (hK ▸ mem_top : x ∈ LinearMap.eqLocus _ _)

omit hc in
/-- Let the operators `A f`, `C f` satisfy the relation of annihilation and creation operators, and
let the vectors `w l` be words in the `C f`. Then the span of the words is invariant. -/
private theorem span_word_invariant {M : Type*} [AddCommGroup M] [Module ℂ M]
    {A C : h → M →ₗ[ℂ] M} {w : List h → M} (hw : ∀ g l, w (g :: l) = C g (w l))
    (hA : ∀ f, A f (w []) = 0)
    (hAC : ∀ f g x, A f (C g x) = (inner ℂ f g : ℂ) • x - C g (A f x)) (f : h) :
    (∀ x ∈ span ℂ (Set.range w), C f x ∈ span ℂ (Set.range w)) ∧
      ∀ x ∈ span ℂ (Set.range w), A f x ∈ span ℂ (Set.range w) := by
  have hC (g) : span ℂ (Set.range w) ≤ (span ℂ (Set.range w)).comap (C g) := by
    refine span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact subset_span ⟨g :: l, hw g l⟩
  refine ⟨hC f, (span_le (p := (span ℂ (Set.range w)).comap (A f))).mpr ?_⟩
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => simp [hA]
  | cons g l ih =>
    change A f (w (g :: l)) ∈ span ℂ (Set.range w)
    rw [hw, hAC]
    exact sub_mem (smul_mem _ _ (subset_span ⟨l, rfl⟩)) (hC g ih)

private theorem span_words_invariant (f : h) :
    letI W := span ℂ (Set.range fun l : List h ↦ (l.map (fieldCreation c)).prod Ω)
    (∀ x ∈ W, fieldCreation c f x ∈ W) ∧ ∀ x ∈ W, fieldAnnihilation c f x ∈ W :=
  span_word_invariant (A := fun f ↦ (fieldAnnihilation c f).toLinearMap)
    (C := fun f ↦ (fieldCreation c f).toLinearMap) (fun g l ↦ by simp)
    (by simpa using hc.fieldAnnihilation_vacuum) hc.fieldAnnihilation_fieldCreation_apply f

/-- The span of the words in the creation operators is invariant under the annihilation operators.
`db: field-annihilation` -/
theorem fieldAnnihilation_mem_span_words (f : h) {x : F}
    (hx : x ∈ span ℂ (Set.range fun l : List h ↦ (l.map (fieldCreation c)).prod Ω)) :
    fieldAnnihilation c f x ∈
      span ℂ (Set.range fun l : List h ↦ (l.map (fieldCreation c)).prod Ω) :=
  (hc.span_words_invariant f).2 x hx

/-- The words `a*(f₁) ⋯ a*(fₘ) Ω` in the creation operators span a dense subspace.
`db: field-creation` -/
theorem dense_span_words :
    Dense (span ℂ (Set.range fun l : List h ↦ (l.map (fieldCreation c)).prod Ω) : Set F) :=
  hc.dense_of_forall_mem (subset_span ⟨[], by simp⟩) fun f x hx ↦ by
    rw [← fieldAnnihilation_add_fieldCreation c f, add_apply]
    exact add_mem ((hc.span_words_invariant f).2 x hx) ((hc.span_words_invariant f).1 x hx)

/-! ### Irreducibility -/

/-- A vector that all annihilation operators map to zero and that is orthogonal to the vacuum is
zero. `db: field-annihilation` -/
theorem eq_zero_of_fieldAnnihilation {y : F} (hy : ∀ f, fieldAnnihilation c f y = 0)
    (hΩ : inner ℂ Ω y = 0) : y = 0 := by
  refine hc.dense_span_words.eq_zero_of_inner_right ℂ fun x hx ↦ ?_
  have hle : span ℂ (Set.range fun l : List h ↦ (l.map (fieldCreation c)).prod Ω) ≤ (ℂ ∙ y)ᗮ := by
    refine span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    refine mem_orthogonal_singleton_iff_inner_left.mpr ?_
    cases l with
    | nil => simpa
    | cons g l => simp [hc.inner_fieldCreation_left, hy]
  exact mem_orthogonal_singleton_iff_inner_left.mp (hle hx)

/-- The field is irreducible: an operator that commutes with it is a scalar.
`module: fock-representation-rules.irreducible` -/
theorem eq_smul_one {T : F →L[ℂ] F} (hT : ∀ f, Commute T (c f)) : ∃ z : ℂ, T = z • 1 := by
  have hT' (f x) : T (c f x) = c f (T x) := DFunLike.congr_fun (hT f).eq x
  refine ⟨inner ℂ Ω (T Ω), hc.ext_of_intertwine ?_ (fun f ↦ c f) hT' fun f x ↦ by simp⟩
  refine sub_eq_zero.mp (hc.eq_zero_of_fieldAnnihilation (fun f ↦ ?_) ?_)
  · have h₁ : T _ = fieldAnnihilation c f _ :=
      map_fieldAnnihilation (c₂ := c) (u := LinearMap.id) hT' f Ω
    rw [hc.fieldAnnihilation_vacuum, map_zero] at h₁
    simp [hc.fieldAnnihilation_vacuum, ← h₁]
  · simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hc.norm_vacuum]

/-! ### Second quantisation -/

include hc₂ in
/-- The span of the pairs of a word in `F` and its image under `u` in `F₂`. An isometry `u`
preserves the inner products, so this is the graph of an isometry on the span of the words. -/
private theorem exists_pairs (u : h →ₗᵢ[ℂ] h₂) : ∃ R : Submodule ℂ (F × F₂), (Ω, Ω₂) ∈ R ∧
    (∀ f, ∀ p ∈ R, (c f p.1, c₂ (u f) p.2) ∈ R) ∧
    ∀ p ∈ R, ∀ q ∈ R, inner ℂ p.1 q.1 = inner ℂ p.2 q.2 := by
  let w (l : List h) : F × F₂ :=
    ((l.map (fieldCreation c)).prod Ω, ((l.map u).map (fieldCreation c₂)).prod Ω₂)
  have hR (f : h) := span_word_invariant
    (A := fun f ↦ (fieldAnnihilation c f).toLinearMap.prodMap
      (fieldAnnihilation c₂ (u f)).toLinearMap)
    (C := fun f ↦ (fieldCreation c f).toLinearMap.prodMap (fieldCreation c₂ (u f)).toLinearMap)
    (w := w) (fun g l ↦ by simp [w])
    (by simp [w, hc.fieldAnnihilation_vacuum, hc₂.fieldAnnihilation_vacuum]) (fun f g x ↦ by
      ext <;> simp [hc.fieldAnnihilation_fieldCreation_apply,
        hc₂.fieldAnnihilation_fieldCreation_apply]) f
  -- a word of positive length is orthogonal to the vacuum
  have hΩ (l : List h) : inner ℂ (w []).1 (w l).1 = inner ℂ (w []).2 (w l).2 := by
    cases l with
    | nil => simp [w, inner_self_eq_norm_sq_to_K, hc.norm_vacuum, hc₂.norm_vacuum]
    | cons g l =>
      rw [← inner_conj_symm, ← inner_conj_symm (w []).2]
      simp [w, hc.inner_fieldCreation_left, hc₂.inner_fieldCreation_left,
        hc.fieldAnnihilation_vacuum, hc₂.fieldAnnihilation_vacuum]
  refine ⟨span ℂ (Set.range w), subset_span ⟨[], by simp [w]⟩, fun f p hp ↦ ?_, fun p hp q hq ↦ ?_⟩
  · convert add_mem ((hR f).2 p hp) ((hR f).1 p hp) using 1
    simp [← add_apply, fieldAnnihilation_add_fieldCreation]
  induction hp using span_induction with
  | zero => simp
  | add p p' _ _ h₁ h₂ => simp [inner_add_left, h₁, h₂]
  | smul z p _ h₁ => simp [inner_smul_left, h₁]
  | mem p hp =>
    obtain ⟨l, rfl⟩ := hp
    induction l generalizing q with
    | cons g l ih =>
      simpa [w, hc.inner_fieldCreation_left, hc₂.inner_fieldCreation_left] using
        ih _ ((hR g).2 q hq)
    | nil =>
      induction hq using span_induction with
      | zero => simp
      | add q q' _ _ h₁ h₂ => simp [inner_add_right, h₁, h₂]
      | smul z q _ h₁ => simp [inner_smul_right, h₁]
      | mem q hq => obtain ⟨l, rfl⟩ := hq; exact hΩ l

include hc₂ in
/-- Second quantisation: a unitary `u : h ≃ h₂` is implemented by exactly one unitary `F ≃ F₂` that
maps vacuum to vacuum. For `u = 1` this is the uniqueness of the Fock representation.
`module: fock-representation-rules.functor` -/
theorem existsUnique_equiv (u : h ≃ₗᵢ[ℂ] h₂) :
    ∃! U : F ≃ₗᵢ[ℂ] F₂, U Ω = Ω₂ ∧ ∀ f x, U (c f x) = c₂ (u f) (U x) := by
  obtain ⟨R, hΩ, hR, hin⟩ := hc.exists_pairs hc₂ u.toLinearIsometry
  let e₁ : R →ₗ[ℂ] F := LinearMap.fst ℂ F F₂ ∘ₗ R.subtype
  let e₂ : R →ₗ[ℂ] F₂ := LinearMap.snd ℂ F F₂ ∘ₗ R.subtype
  have h₁ : DenseRange e₁ := hc.dense_of_forall_mem (W := LinearMap.range e₁) ⟨⟨_, hΩ⟩, rfl⟩ (by
    rintro f _ ⟨p, rfl⟩
    exact ⟨⟨_, hR f p p.2⟩, rfl⟩)
  have h₂ : DenseRange e₂ := hc₂.dense_of_forall_mem (W := LinearMap.range e₂) ⟨⟨_, hΩ⟩, rfl⟩ (by
    rintro f _ ⟨p, rfl⟩
    exact ⟨⟨_, hR (u.symm f) p p.2⟩, by simp [e₂]⟩)
  let U := (LinearEquiv.refl ℂ R).extendOfIsometry e₁ e₂ h₁ h₂ fun p ↦ by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (e₁ p)]
    exact congrArg (fun z : ℂ ↦ √(RCLike.re z)) (hin p p.2 p p.2).symm
  have hU (p : F × F₂) (hp : p ∈ R) : U p.1 = p.2 :=
    (LinearEquiv.refl ℂ R).extendOfIsometry_eq e₁ e₂ h₁ h₂ _ ⟨p, hp⟩
  have hUc (f x) : U (c f x) = c₂ (u f) (U x) := by
    refine h₁.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun p ↦ ?_
    exact (hU _ (hR f p p.2)).trans (congrArg (c₂ (u f)) (hU p p.2).symm)
  refine ⟨U, ⟨hU _ hΩ, hUc⟩, fun V hV ↦ LinearIsometryEquiv.ext fun x ↦ ?_⟩
  exact DFunLike.congr_fun (hc.ext_of_intertwine (V := (V : F →L[ℂ] F₂)) (W := (U : F →L[ℂ] F₂))
    (hV.1.trans (hU _ hΩ).symm) (fun f ↦ c₂ (u f)) hV.2 hUc) x

/-- Second quantisation as a homomorphism on the group of unitaries of `h`, which need not be
complete. `db: fock-representation` -/
theorem exists_monoidHom : ∃ Γ : (h ≃ₗᵢ[ℂ] h) →* (F ≃ₗᵢ[ℂ] F),
    ∀ u, Γ u Ω = Ω ∧ ∀ f x, Γ u (c f x) = c (u f) (Γ u x) := by
  choose Γ hΓ hu using hc.existsUnique_equiv hc
  exact ⟨MonoidHom.mk' Γ fun u v ↦ (hu (u * v) _ ⟨by simp [hΓ], fun f x ↦ by simp [hΓ]⟩).symm, hΓ⟩

/-- Second quantisation is a homomorphism from the unitary group of `h` to the unitary group of `F`,
and it maps strongly continuous families to strongly continuous families.
`module: fock-representation-rules.unitary` -/
theorem exists_unitary [CompleteSpace h] :
    ∃ Γ : unitary (h →L[ℂ] h) →* unitary (F →L[ℂ] F),
      (∀ u, (Γ u : F →L[ℂ] F) Ω = Ω ∧
        ∀ f, (Γ u : F →L[ℂ] F) * c f = c ((u : h →L[ℂ] h) f) * (Γ u : F →L[ℂ] F)) ∧
      ∀ {X : Type*} [TopologicalSpace X] (u : X → unitary (h →L[ℂ] h)),
        (∀ f, Continuous fun x ↦ (u x : h →L[ℂ] h) f) →
        ∀ ξ, Continuous fun x ↦ (Γ (u x) : F →L[ℂ] F) ξ := by
  obtain ⟨Γ, hΓ⟩ := hc.exists_monoidHom
  refine ⟨Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    (Γ.comp Unitary.linearIsometryEquiv.toMonoidHom), fun u ↦
      ⟨(hΓ (Unitary.linearIsometryEquiv u)).1, fun f ↦ ContinuousLinearMap.ext
        ((hΓ (Unitary.linearIsometryEquiv u)).2 f)⟩, fun {X} _ u hu ξ ↦ ?_⟩
  refine LinearIsometryEquiv.continuous_apply_of_dense
    (U := fun x ↦ Γ (Unitary.linearIsometryEquiv (u x))) hc.dense_span_words (fun x hx ↦ ?_) ξ
  induction hx using span_induction with
  | zero => simpa using continuous_const
  | add x y _ _ hx hy => exact (hx.add hy).congr fun _ ↦ (map_add _ x y).symm
  | smul z x _ hx => exact (hx.const_smul z).congr fun _ ↦ (map_smul _ z x).symm
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have hw (x : X) := map_fieldCreation_word (c₂ := c)
      (u := (Unitary.linearIsometryEquiv (u x)).toLinearMap)
      (V := (Γ (Unitary.linearIsometryEquiv (u x)) : F →L[ℂ] F)) (hΓ _).2 l Ω
    refine Continuous.congr ?_ fun x ↦ (hw x).symm
    clear hw
    induction l with
    | nil => simpa [(hΓ _).1] using continuous_const
    | cons g l ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      exact ((continuous_fieldCreation hc.isSelfAdjoint hc.mul_self).comp (hu g)).clm_apply ih

/-! ### Even part and parity -/

omit hc in
/-- The closed even subspace, the range of every even part. -/
private theorem exists_even_submodule (_hc : IsFockRep c Ω) : ∃ E : Submodule ℂ F,
    (E : Set F) = closure ((fun T : F →L[ℂ] F ↦ T Ω) ''
      (Algebra.adjoin ℂ {T | ∃ f g, T = c f * c g} : Set (F →L[ℂ] F))) ∧
    Ω ∈ E ∧ ∀ f g, ∀ x ∈ E, c f (c g x) ∈ E := by
  let A := Algebra.adjoin ℂ {T : F →L[ℂ] F | ∃ f g, T = c f * c g}
  let W := A.toSubmodule.map (ContinuousLinearMap.apply ℂ F Ω).toLinearMap
  refine ⟨W.topologicalClosure, rfl, W.le_topologicalClosure ⟨1, one_mem A, rfl⟩,
    fun f g x hx ↦ map_mem_closure (f := c f * c g) (c f * c g).continuous hx ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨c f * c g * T, A.mul_mem (Algebra.subset_adjoin ⟨f, g, rfl⟩) hT, rfl⟩

/-- There is a parity operator: a self-adjoint unitary that fixes the vacuum and anticommutes with
the field. `module: fock-representation-rules.exists_parity` -/
theorem exists_parity :
    ∃ P : F →L[ℂ] F, IsSelfAdjoint P ∧ P * P = 1 ∧ P Ω = Ω ∧ ∀ f, P * c f = -(c f * P) := by
  obtain ⟨P, ⟨hΩ, hP⟩, -⟩ := hc.existsUnique_equiv hc (LinearIsometryEquiv.neg ℂ)
  have hP' (f x) : P (c f x) = -c f (P x) := by simp [hP]
  have hPP : (P : F →L[ℂ] F) * P = 1 := hc.ext_of_intertwine (by simp [hΩ]) (fun f ↦ c f)
    (fun f x ↦ by simp [hP']) fun f x ↦ rfl
  refine ⟨P, ?_, hPP, hΩ, fun f ↦ ContinuousLinearMap.ext (hP' f)⟩
  refine (isSelfAdjoint_iff_isSymmetric).mpr fun x y ↦ ?_
  have hy : P (P y) = y := DFunLike.congr_fun hPP y
  exact (congrArg _ hy.symm).trans (P.inner_map_map x (P y))

/-- A bounded operator that fixes the vacuum and anticommutes with the field is unique. -/
private theorem parity_eq {P P₀ : F →L[ℂ] F} (hP : P Ω = Ω)
    (hPc : ∀ f, P * c f = -(c f * P)) (hP₀ : P₀ Ω = Ω) (hPc₀ : ∀ f, P₀ * c f = -(c f * P₀)) :
    P = P₀ :=
  hc.ext_of_intertwine (hP.trans hP₀.symm) (fun f x ↦ -c f x)
    (fun f ↦ DFunLike.congr_fun (hPc f)) fun f ↦ DFunLike.congr_fun (hPc₀ f)

/-- The range of an even part is the `+1` eigenspace of the parity, and its orthogonal complement is
the `-1` eigenspace. `module: fock-representation-rules.parity` -/
theorem mem_range_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {P : F →L[ℂ] F} (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) (x : F) :
    (x ∈ Set.range j ↔ P x = x) ∧ (x ∈ (LinearMap.range j.toLinearMap)ᗮ ↔ P x = -x) := by
  obtain ⟨E, hE, hΩ, hcE⟩ := hc.exists_even_submodule
  have hjE : LinearMap.range j.toLinearMap = E := SetLike.coe_injective (hj.trans hE.symm)
  have hPs : IsSelfAdjoint P := by
    obtain ⟨P₀, h₁, -, h₂, h₃⟩ := hc.exists_parity
    rwa [hc.parity_eq hP hPc h₂ h₃]
  have hPc' (f x) : P (c f x) = -c f (P x) := DFunLike.congr_fun (hPc f) x
  have hfix : ∀ x ∈ E, P x = x := by
    have hA : ∀ T ∈ Algebra.adjoin ℂ {T : F →L[ℂ] F | ∃ f g, T = c f * c g}, Commute P T :=
      fun T hT ↦ by
        induction hT using Algebra.adjoin_induction with
        | mem T hT =>
          obtain ⟨f, g, rfl⟩ := hT
          exact ContinuousLinearMap.ext fun x ↦ by simp [hPc']
        | algebraMap z => exact Algebra.commutes z P |>.symm
        | add S T _ _ hS hT => exact hS.add_right hT
        | mul S T _ _ hS hT => exact hS.mul_right hT
    intro x hx
    rw [← SetLike.mem_coe, hE] at hx
    refine closure_minimal (t := {x | P x = x}) ?_ (isClosed_eq P.continuous continuous_id) hx
    rintro _ ⟨T, hT, rfl⟩
    exact (DFunLike.congr_fun (hA T hT).eq Ω).trans (congrArg T hP)
  -- twice the projection `(1 + P) / 2` maps into `E`
  have hQ (x : F) : x + P x ∈ E := by
    let Q : F →L[ℂ] F := 1 + P
    let K : Submodule ℂ F := E.comap Q.toLinearMap ⊓ ⨅ g, E.comap (Q * c g).toLinearMap
    have hK (y : F) : y ∈ K ↔ y + P y ∈ E ∧ ∀ g, c g y - c g (P y) ∈ E := by
      simp [K, Q, hPc', sub_eq_add_neg]
    have hd : Dense (K : Set F) := by
      refine hc.dense_of_forall_mem ((hK Ω).mpr ?_) fun f y hy ↦ (hK _).mpr ⟨?_, fun g ↦ ?_⟩
      · simpa [hP] using add_mem hΩ hΩ
      · simpa [hPc', sub_eq_add_neg] using ((hK y).mp hy).2 f
      · simpa [hPc'] using hcE g f _ ((hK y).mp hy).1
    exact closure_minimal (fun y hy ↦ ((hK y).mp hy).1)
      ((hE ▸ isClosed_closure : IsClosed (E : Set F)).preimage Q.continuous) (hd x)
  have hPi (y z : F) : inner ℂ (P y) z = inner ℂ y (P z) :=
    (isSelfAdjoint_iff_isSymmetric.mp hPs) y z
  have hx : x ∈ Set.range j ↔ x ∈ E := by rw [← hjE]; rfl
  rw [hx, hjE]
  refine ⟨⟨hfix x, fun hx ↦ ?_⟩, fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · have := E.smul_mem (2⁻¹ : ℂ) (hQ x)
    rwa [hx, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero] at this
  · refine eq_neg_of_add_eq_zero_right ((inner_self_eq_zero (𝕜 := ℂ)).mp ?_)
    rw [inner_add_right, ← hPi, hfix _ (hQ x), hx _ (hQ x), add_zero]
  · have h₁ := hPi y x
    rw [hfix y hy, hx, inner_neg_right] at h₁
    exact self_eq_neg.mp h₁

omit [CompleteSpace F] hc in
/-- Every Fock representation has an even part. `module: fock-representation-rules.even_part` -/
theorem exists_isEvenPart {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (j : H →ₗᵢ[ℂ] F), IsEvenPart c Ω j := by
  obtain ⟨E, hE, -⟩ := hc.exists_even_submodule
  exact ⟨E, inferInstance, inferInstance,
    (hE ▸ isClosed_closure : IsClosed (E : Set F)).completeSpace_coe, E.subtypeₗᵢ,
    Subtype.range_coe.trans hE⟩

/-! ### The occupation basis -/

section basis

variable {ι : Type*} {e : ι → h} (he : Orthonormal ℂ e)

include he

/-- The number operator `a*ᵢ aᵢ` is `1` on a word that contains `i` and `0` on the others. -/
private theorem occupation (i : ι) (l : List ι) :
    (i ∉ l → fieldAnnihilation c (e i) (((l.map e).map (fieldCreation c)).prod Ω) = 0) ∧
      (i ∈ l → fieldCreation c (e i)
        (fieldAnnihilation c (e i) (((l.map e).map (fieldCreation c)).prod Ω)) =
          ((l.map e).map (fieldCreation c)).prod Ω) := by
  have hsq (x : F) : fieldCreation c (e i) (fieldCreation c (e i) x) = 0 :=
    DFunLike.congr_fun (fieldCreation_mul_self hc.mul_self (e i)) x
  induction l with
  | nil => simp [hc.fieldAnnihilation_vacuum]
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      hc.fieldAnnihilation_fieldCreation_apply]
    by_cases hik : i = k
    · subst hik
      simp [he.1 i, hsq, inner_self_eq_norm_sq_to_K]
    · have hanti (x : F) : fieldCreation c (e i) (fieldCreation c (e k) x) =
          -fieldCreation c (e k) (fieldCreation c (e i) x) :=
        eq_neg_of_add_eq_zero_left
          (DFunLike.congr_fun (fieldCreation_anticomm hc.mul_self (e i) (e k)) x)
      rw [he.2 hik, zero_smul, zero_sub]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [ih.1 (by simp_all), map_zero, neg_zero]
      · rw [map_neg, hanti, neg_neg, ih.2 (by simp_all)]

/-- A word without repetition is a unit vector. -/
private theorem norm_word {l : List ι} (hl : l.Nodup) :
    ‖((l.map e).map (fieldCreation c)).prod Ω‖ = 1 := by
  induction l with
  | nil => simpa using hc.norm_vacuum
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (ofReal_injective ?_)
    set v := ((l.map e).map (fieldCreation c)).prod Ω
    change ((‖fieldCreation c (e i) v‖ ^ 2 : ℝ) : ℂ) = _
    have hv : (inner ℂ v v : ℂ) = 1 := by simp [inner_self_eq_norm_sq_to_K, ih hl]
    have hi' : (inner ℂ (e i) (e i) : ℂ) = 1 := by simp [inner_self_eq_norm_sq_to_K, he.1 i]
    have hn := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (fieldCreation c (e i) v)
    rw [hc.inner_fieldCreation_left, hc.fieldAnnihilation_fieldCreation_apply,
      (hc.occupation he i l).1 hi, map_zero, sub_zero, hi', one_smul, hv] at hn
    simpa using hn.symm

/-- The words of the finite subsets of an orthonormal family are orthonormal. -/
private theorem orthonormal_word :
    Orthonormal ℂ fun S : Finset ι ↦ ((S.toList.map e).map (fieldCreation c)).prod Ω := by
  refine ⟨fun S ↦ hc.norm_word he S.nodup_toList, ?_⟩
  have key {S T : Finset ι} {i : ι} (hS : i ∈ S) (hT : i ∉ T) :
      inner ℂ (((S.toList.map e).map (fieldCreation c)).prod Ω)
        (((T.toList.map e).map (fieldCreation c)).prod Ω) = 0 := by
    rw [← (hc.occupation he i S.toList).2 (by simpa), hc.inner_fieldCreation_left,
      (hc.occupation he i T.toList).1 (by simpa), inner_zero_right]
  intro S T hST
  by_cases h : S ⊆ T
  · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp fun h' ↦ hST (h.antisymm h')
    exact inner_eq_zero_symm.mp (key hi hi')
  · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp h
    exact key hi hi'

omit he

/-- Words of the same creation operators in a different order differ by a scalar. -/
private theorem word_perm {l l' : List h} (hl : l.Perm l') : ∃ ζ : ℂ,
    (l.map (fieldCreation c)).prod Ω = ζ • (l'.map (fieldCreation c)).prod Ω := by
  induction hl with
  | nil => exact ⟨1, by simp⟩
  | cons g _ ih =>
    obtain ⟨ζ, hζ⟩ := ih
    exact ⟨ζ, by simp [hζ]⟩
  | swap f g l =>
    refine ⟨-1, ?_⟩
    have := eq_neg_of_add_eq_zero_left (fieldCreation_anticomm hc.mul_self g f)
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, this]
    simp
  | trans _ _ h₁ h₂ =>
    obtain ⟨ζ, hζ⟩ := h₁
    obtain ⟨ξ, hξ⟩ := h₂
    exact ⟨ζ * ξ, by rw [hζ, hξ, smul_smul]⟩

/-- The words of the finite subsets of a Hilbert basis span a dense subspace. -/
private theorem dense_span_finset_word (e : HilbertBasis ι ℂ h) :
    (span ℂ (Set.range fun S : Finset ι ↦
      ((S.toList.map e).map (fieldCreation c)).prod Ω)).topologicalClosure = ⊤ := by
  classical
  set W := span ℂ (Set.range fun S : Finset ι ↦ ((S.toList.map e).map (fieldCreation c)).prod Ω)
  have hW (i : ι) : ∀ x ∈ W, fieldCreation c (e i) x ∈ W := by
    refine (span_le (p := W.comap (fieldCreation c (e i)).toLinearMap)).mpr ?_
    rintro _ ⟨S, rfl⟩
    change fieldCreation c (e i) (((S.toList.map e).map (fieldCreation c)).prod Ω) ∈ W
    by_cases hi : i ∈ S
    · rw [← (hc.occupation e.orthonormal i S.toList).2 (by simpa)]
      have := DFunLike.congr_fun (fieldCreation_mul_self hc.mul_self (e i))
      simp only [mul_apply_eq_comp] at this
      simp [this]
    · obtain ⟨ζ, hζ⟩ := hc.word_perm ((Finset.toList_insert hi).symm.map e)
      rw [List.map_cons, List.map_cons, List.prod_cons, mul_apply_eq_comp] at hζ
      exact hζ ▸ smul_mem _ _ (subset_span ⟨insert i S, rfl⟩)
  -- by continuity in `f` every creation operator maps the closure into itself
  have hK (f : h) : ∀ x ∈ W.topologicalClosure, fieldCreation c f x ∈ W.topologicalClosure := by
    intro x hx
    have hs : ∀ f ∈ span ℂ (Set.range e), fieldCreation c f x ∈ W.topologicalClosure := by
      intro f hf
      induction hf using span_induction with
      | mem f hf =>
        obtain ⟨i, rfl⟩ := hf
        exact map_mem_closure (fieldCreation c (e i)).continuous hx (hW i)
      | zero => simp
      | add f g _ _ hf hg => simpa using add_mem hf hg
      | smul z f _ hf => simpa using smul_mem _ z hf
    have hf : f ∈ (span ℂ (Set.range e)).topologicalClosure := e.dense_span ▸ mem_top
    have hcl : IsClosed {f | fieldCreation c f x ∈ W.topologicalClosure} :=
      W.isClosed_topologicalClosure.preimage
        ((continuous_fieldCreation hc.isSelfAdjoint hc.mul_self).clm_apply continuous_const)
    exact closure_minimal (fun f hf ↦ hs f hf) hcl hf
  refine eq_top_iff.mpr fun x _ ↦ closure_minimal ?_ W.isClosed_topologicalClosure
    (hc.dense_span_words x)
  refine (span_le (p := W.topologicalClosure)).mpr ?_
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => exact W.le_topologicalClosure (subset_span ⟨∅, by simp⟩)
  | cons g l ih => exact hK g _ ih

end basis

/-- The occupation basis: for a Hilbert basis `e` of `h` the ordered products of the creation
operators of `e i`, `i ∈ S`, map the vacuum to a Hilbert basis of `F`, indexed by the finite sets
`S`. The even part contains the vectors of the even `S` and is orthogonal to the others. If `u` is
diagonal in `e`, then an operator that implements `u` is diagonal in the occupation basis.
`module: fock-representation-rules.basis` -/
theorem exists_occupation_basis {ι : Type*} (e : HilbertBasis ι ℂ h) :
    ∃ b : HilbertBasis (Finset ι) ℂ F, b ∅ = Ω ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (j : H →ₗᵢ[ℂ] F), IsEvenPart c Ω j → ∀ S : Finset ι,
          (Even S.card → b S ∈ Set.range j) ∧
          (¬ Even S.card → b S ∈ (LinearMap.range j.toLinearMap)ᗮ)) ∧
      ∀ (u : h →ₗ[ℂ] h) (z : ι → ℂ) (U : F →L[ℂ] F), (∀ i, u (e i) = z i • e i) → U Ω = Ω →
        (∀ f, U * c f = c (u f) * U) → ∀ S, U (b S) = (∏ i ∈ S, z i) • b S := by
  have hU (u : h →ₗ[ℂ] h) (z : ι → ℂ) (U : F →L[ℂ] F) (hu : ∀ i, u (e i) = z i • e i)
      (hUΩ : U Ω = Ω) (hUc : ∀ f, U * c f = c (u f) * U) (S : Finset ι) :
      U (((S.toList.map e).map (fieldCreation c)).prod Ω) =
        (∏ i ∈ S, z i) • ((S.toList.map e).map (fieldCreation c)).prod Ω := by
    rw [map_fieldCreation_word (c₂ := c) (u := u) (fun f ↦ DFunLike.congr_fun (hUc f)), hUΩ,
      ← Finset.prod_map_toList]
    induction S.toList with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, hu, fieldCreation_smul,
        smul_apply, map_smul, smul_smul, mul_comm]
  refine ⟨.mk (hc.orthonormal_word e.orthonormal) (hc.dense_span_finset_word e).ge, by simp,
    fun j hj S ↦ ?_, fun u z U hu hUΩ hUc S ↦ by simpa using hU u z U hu hUΩ hUc S⟩
  obtain ⟨P, -, -, hP, hPc⟩ := hc.exists_parity
  have hPS := hU (-LinearMap.id) (fun _ ↦ -1) P (fun i ↦ by simp) hP
    (fun f ↦ by simp [hPc]) S
  rw [Finset.prod_const] at hPS
  rw [HilbertBasis.coe_mk]
  refine ⟨fun h ↦ (hc.mem_range_iff hj hP hPc _).1.mpr ?_,
    fun h ↦ (hc.mem_range_iff hj hP hPc _).2.mpr ?_⟩
  · rw [hPS, h.neg_one_pow, one_smul]
  · rw [hPS, (Nat.not_even_iff_odd.mp h).neg_one_pow, neg_one_smul]

end IsFockRep

end CftAnyons
