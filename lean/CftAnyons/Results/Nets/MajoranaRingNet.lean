/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaRing
import CftAnyons.ForMathlib.IsometryApproximants
import CftAnyons.ForMathlib.SeqMemTendsto
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.MajoranaRing
import CftAnyons.Results.Nets.SampledFields
import CftAnyons.Results.Nets.TwoBranchNet

/-!
# The lattice algebras of an arc of the critical Majorana ring converge to the algebra of the arc

Let the even parts `K r` of Fock representations of the modes of the rings with `4 r` sites be
embedded by isometries `V r` into the even part `H` of a Fock representation of two branches of the
real fermion. An operator on `H` lies in the even algebra of the proper arc `I` if and only if it is
the limit of a bounded sequence of operators from the even algebras of the sites in `I`, in the
strong topology together with the adjoints. Weak limits of bounded sequences also lie in the algebra
of `I`.

A product of two fields localised in `I` has approximants in norm on `H`, because every vector
localised in `I` is a limit of combinations of the sites in `I`. Kaplansky's density theorem gives
the bounded sequence for every operator of the algebra. Conversely, the lattice algebras of disjoint
arcs commute. So a weak limit commutes with the algebra of the complementary arc, and Haag duality
puts it into the algebra of `I`.

## Implementation notes

The factor `2` in the bound comes from the decomposition of an operator into two self-adjoint ones.
-/

@[expose] public section

open ContinuousLinearMap Filter
open scoped InnerProductSpace Topology

namespace CftAnyons

/-! ### Generators -/

section generators

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

variable (c j) in
/-- The restriction of the product of two fields to the even part. -/
private noncomputable def evenPair (f g : h) : H →L[ℂ] H :=
  adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap

private theorem adjoint_evenPair (hc : IsFockRep c Ω) (f g : h) :
    adjoint (evenPair c j f g) = evenPair c j g f := by
  rw [evenPair, adjoint_comp, adjoint_comp, adjoint_adjoint, ← star_eq_adjoint (c f * c g),
    star_mul, (hc.isSelfAdjoint f).star_eq, (hc.isSelfAdjoint g).star_eq]
  rfl

private theorem apply_evenPair (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) (f g : h) (x : H) :
    j (evenPair c j f g x) = c f (c g (j x)) :=
  apply_adjoint_generator (hj.apply_mem_range hc) f g x

/-- An operator that commutes with the generators lies in the commutant of the even algebra. -/
private theorem mem_commutant_of_commute (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {S : Set h}
    {T : H →L[ℂ] H} (hT : ∀ f ∈ S, ∀ g ∈ S, Commute T (evenPair c j f g)) :
    T ∈ (evenAlgebra c j S).commutant := by
  refine (mem_evenAlgebra_commutant_iff hc (hj.apply_mem_range hc) S T).2 fun f hf g hg x ↦ ?_
  rw [← apply_evenPair hc hj]
  exact congrArg j (DFunLike.congr_fun (hT f hf g hg).eq x).symm

/-- The even algebra lies in the bicommutant of its generators. -/
private theorem mem_centralizer_centralizer (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {S : Set h}
    {T : H →L[ℂ] H} (hT : T ∈ evenAlgebra c j S) :
    T ∈ Set.centralizer (Set.centralizer {P | ∃ f ∈ S, ∃ g ∈ S, P = evenPair c j f g}) :=
  fun _ hR ↦ (VonNeumannAlgebra.mem_commutant_iff.1 (mem_commutant_of_commute hc hj
    fun f hf g hg ↦ (hR _ ⟨f, hf, g, hg, rfl⟩).symm) T hT).symm

/-- The field depends continuously on the vector. -/
private theorem continuous_field_of_isFockRep (hc : IsFockRep c Ω) : Continuous c :=
  (AddMonoidHomClass.isometry_of_norm c hc.norm_apply).continuous

private theorem tendsto_evenPair (hc : IsFockRep c Ω) {l : Filter ℕ} {f' g' : ℕ → h} {f g : h}
    (hf : Tendsto f' l (𝓝 f)) (hg : Tendsto g' l (𝓝 g)) :
    Tendsto (fun r ↦ evenPair c j (f' r) (g' r)) l (𝓝 (evenPair c j f g)) := by
  have hcont := continuous_field_of_isFockRep hc
  have hj : Continuous fun T : F →L[ℂ] F ↦
      adjoint j.toContinuousLinearMap ∘L T ∘L j.toContinuousLinearMap :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact (hj.tendsto (c f * c g)).comp
    (((hcont.tendsto f).comp hf).mul ((hcont.tendsto g).comp hg))

/-- The even algebra contains the products of two fields from the real span. -/
private theorem evenPair_mem_of_mem_span (hc : IsFockRep c Ω) {S : Set h} {f g : h}
    (hf : f ∈ Submodule.span ℝ S) (hg : g ∈ Submodule.span ℝ S) :
    evenPair c j f g ∈ evenAlgebra c j S := by
  have hle : evenAlgebra c j (Submodule.span ℝ S : Set h) ≤ evenAlgebra c j S :=
    evenAlgebra_mono hc j subset_closure
  have hmem : evenPair c j f g ∈ evenAlgebra c j (Submodule.span ℝ S : Set h) :=
    generator_mem_evenAlgebra c j hf hg
  exact hle hmem

/-- An embedding of Fock representations intertwines the products of two fields on the even
parts. -/
private theorem apply_evenPair_eq {h₁ F₁ H₁ : Type*} [NormedAddCommGroup h₁]
    [InnerProductSpace ℂ h₁] [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {c₁ : h₁ →ₗ[ℝ] (F₁ →L[ℂ] F₁)} {Ω₁ : F₁} {j₁ : H₁ →ₗᵢ[ℂ] F₁} {w : h₁ → h} {U : F₁ → F}
    {V : H₁ → H} (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) (hc₁ : IsFockRep c₁ Ω₁)
    (hj₁ : IsEvenPart c₁ Ω₁ j₁) (hUc : ∀ f x, U (c₁ f x) = c (w f) (U x))
    (hV : ∀ x, j (V x) = U (j₁ x)) (f g : h₁) (y : H₁) :
    V (evenPair c₁ j₁ f g y) = evenPair c j (w f) (w g) (V y) := by
  apply j.injective
  rw [hV, apply_evenPair hc₁ hj₁, apply_evenPair hc hj, hUc, hUc, hV]

end generators

/-- Every vector of two branches is a limit of vectors of the rings. -/
private theorem exists_tendsto_majoranaRingEmbedding (f : TwoBranchL2) :
    ∃ g : ∀ r, MajoranaRingModes r,
      Tendsto (fun r ↦ majoranaRingEmbedding r (g r)) atTop (𝓝 f) := by
  obtain ⟨L, hL, hmem⟩ := Submodule.exists_isClosed_mem_iff_exists_seq_tendsto
    fun r ↦ LinearMap.range (majoranaRingEmbedding r).toLinearMap
  have hfL : f ∈ L := by
    refine closure_minimal (Submodule.span_le.2 ?_) hL (dense_span_twoBranchBasisVector f)
    rintro _ ⟨⟨β, m⟩, rfl⟩
    refine (hmem _).2 ⟨fun r ↦ majoranaRingEmbedding r (if hm : m < r then
      EuclideanSpace.single (β, ⟨m, hm⟩) 1 else 0), fun r ↦ ⟨_, rfl⟩, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with r hr
    rw [dite_eq_left hr, majoranaRingEmbedding_single]
  obtain ⟨g, hg, hgf⟩ := (hmem f).1 hfL
  choose v hv using hg
  exact ⟨v, hgf.congr fun r ↦ (hv r).symm⟩

/-! ### Embeddings of Fock representations -/

section embeddings

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
  {h' F' K : ℕ → Type*} [∀ r, NormedAddCommGroup (h' r)] [∀ r, InnerProductSpace ℂ (h' r)]
  [∀ r, NormedAddCommGroup (F' r)] [∀ r, InnerProductSpace ℂ (F' r)] [∀ r, CompleteSpace (F' r)]
  [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)] [∀ r, CompleteSpace (K r)]
  {c' : ∀ r, h' r →ₗ[ℝ] (F' r →L[ℂ] F' r)} {Ω' : ∀ r, F' r} {j' : ∀ r, K r →ₗᵢ[ℂ] F' r}
  {w : ∀ r, h' r →ₗᵢ[ℂ] h}

variable (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
  (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
  {U : ∀ r, F' r →ₗᵢ[ℂ] F} (hUc : ∀ r f x, U r (c' r f x) = c (w r f) (U r x))
  {V : ∀ r, K r →ₗᵢ[ℂ] H} (hV : ∀ r x, j (V r x) = U r (j' r x))

include hc hj hc' hj' hUc hV

/-- If the one-particle spaces `h' r` approximate every vector of `h`, then the projections onto the
even parts `K r` converge strongly to the identity. -/
private theorem tendsto_embedding_adjoint (hU : ∀ r, U r (Ω' r) = Ω)
    (hw : ∀ f : h, ∃ g : ∀ r, h' r, Tendsto (fun r ↦ w r (g r)) atTop (𝓝 f)) (ξ : H) :
    Tendsto (fun r ↦ V r (adjoint (V r).toContinuousLinearMap ξ)) atTop (𝓝 ξ) := by
  -- The limits of the vectors of the even parts contain the vacuum and are invariant under two
  -- fields.
  obtain ⟨L, hL, hmem⟩ := Submodule.exists_isClosed_mem_iff_exists_seq_tendsto
    fun r ↦ LinearMap.range ((U r).toLinearMap ∘ₗ (j' r).toLinearMap)
  have hrange : Set.range j ⊆ L := by
    refine hj.range_subset hL ((hmem Ω).2 ⟨fun _ ↦ Ω, fun r ↦ ?_, tendsto_const_nhds⟩)
      fun f g x hx ↦ ?_
    · obtain ⟨y, hy⟩ := (hj' r).vacuum_mem_range
      exact ⟨y, (congrArg (U r) hy).trans (hU r)⟩
    · obtain ⟨y, hy, hyx⟩ := (hmem x).1 hx
      choose z hz using hy
      obtain ⟨f', hf'⟩ := hw f
      obtain ⟨g', hg'⟩ := hw g
      have hcont := continuous_field_of_isFockRep hc
      have happ := (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F) (F := F)).continuous
      have hlim : Tendsto (fun r ↦ c (w r (f' r)) (c (w r (g' r)) (y r))) atTop
          (𝓝 (c f (c g x))) :=
        (happ.tendsto (c f, c g x)).comp (((hcont.tendsto f).comp hf').prodMk_nhds
          ((happ.tendsto (c g, x)).comp (((hcont.tendsto g).comp hg').prodMk_nhds hyx)))
      refine (hmem _).2 ⟨_, fun r ↦ ?_, hlim⟩
      obtain ⟨u, hu⟩ := (hj' r).apply_mem_range (hc' r) (f' r) (g' r) (z r)
      refine ⟨u, (congrArg (U r) hu).trans ?_⟩
      rw [hUc, hUc, ← hz r]
      rfl
  obtain ⟨y, hy, hyξ⟩ := (hmem _).1 (hrange ⟨ξ, rfl⟩)
  choose z hz using hy
  refine LinearIsometry.tendsto_apply_adjoint_of_tendsto (y := z)
    (j.isometry.isEmbedding.tendsto_nhds_iff.2 (hyξ.congr fun r ↦ ?_))
  exact (hz r).symm.trans (hV r _).symm

/-- If the vectors `f` and `g` are limits of real combinations of vectors of the sets `S r`, then
the product of the fields of `f` and `g` has approximants in the even algebras of the sets `S r`. -/
private theorem exists_approximants {S : ∀ r, Set (h' r)} {f g : h}
    (hf : ∃ f' : ∀ r, h' r, (∀ r, f' r ∈ Submodule.span ℝ (S r)) ∧
      Tendsto (fun r ↦ w r (f' r)) atTop (𝓝 f))
    (hg : ∃ g' : ∀ r, h' r, (∀ r, g' r ∈ Submodule.span ℝ (S r)) ∧
      Tendsto (fun r ↦ w r (g' r)) atTop (𝓝 g)) :
    ∃ (X : ∀ r, K r →L[ℂ] K r) (Q : ℕ → H →L[ℂ] H),
      (∀ r, X r ∈ evenAlgebra (c' r) (j' r) (S r)) ∧
      (∀ r y, V r (X r y) = Q r (V r y)) ∧ (∀ r y, V r (adjoint (X r) y) = adjoint (Q r) (V r y)) ∧
      Tendsto Q atTop (𝓝 (evenPair c j f g)) := by
  obtain ⟨f', hf', hlimf⟩ := hf
  obtain ⟨g', hg', hlimg⟩ := hg
  refine ⟨fun r ↦ evenPair (c' r) (j' r) (f' r) (g' r),
    fun r ↦ evenPair c j (w r (f' r)) (w r (g' r)), fun r ↦ ?_, fun r y ↦ ?_, fun r y ↦ ?_, ?_⟩
  · exact evenPair_mem_of_mem_span (hc' r) (hf' r) (hg' r)
  · exact apply_evenPair_eq hc hj (hc' r) (hj' r) (hUc r) (hV r) _ _ y
  · rw [adjoint_evenPair (hc' r), adjoint_evenPair hc]
    exact apply_evenPair_eq hc hj (hc' r) (hj' r) (hUc r) (hV r) _ _ y
  · exact tendsto_evenPair hc hlimf hlimg

end embeddings

/-- A space with maps from finite-dimensional spaces whose ranges approximate every vector is
separable. -/
private theorem separableSpace_of_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ → Type*} [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
    [∀ r, FiniteDimensional ℂ (K r)] {V : ∀ r, K r →ₗᵢ[ℂ] H}
    (hV : ∀ ξ, ∃ y : ∀ r, K r, Tendsto (fun r ↦ V r (y r)) atTop (𝓝 ξ)) :
    TopologicalSpace.SeparableSpace H := by
  have h : TopologicalSpace.IsSeparable (⋃ r, Set.range (V r)) := .iUnion fun r ↦ by
    have := FiniteDimensional.proper ℂ (K r)
    exact TopologicalSpace.isSeparable_range (V r).continuous
  refine TopologicalSpace.isSeparable_univ_iff.1 (h.closure.mono fun ξ _ ↦ ?_)
  obtain ⟨y, hy⟩ := hV ξ
  exact mem_closure_of_tendsto hy (.of_forall fun r ↦ Set.mem_iUnion.2 ⟨r, _, rfl⟩)

/-! ### The algebras of an arc -/

/-- **Weak limits.** Let `A r` be a bounded sequence of operators from the even algebras of the
sites in the proper arc `I`, on the even parts `K r` of the rings. If along some filter the matrix
coefficients of `V r (A r) (V r)†` converge to those of `T`, then `T` lies in the even algebra of
`I`. `module: majorana-ring-net.weak` -/
theorem mem_twoBranch_of_weakLimit
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    {F' K : ℕ → Type*} [∀ r, NormedAddCommGroup (F' r)] [∀ r, InnerProductSpace ℂ (F' r)]
    [∀ r, CompleteSpace (F' r)] [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
    [∀ r, FiniteDimensional ℂ (K r)] [∀ r, CompleteSpace (K r)]
    {c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)} {Ω' : ∀ r, F' r}
    {j' : ∀ r, K r →ₗᵢ[ℂ] F' r} (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
    (U : ∀ r, F' r →ₗᵢ[ℂ] F) (hU : ∀ r, U r (Ω' r) = Ω)
    (hUc : ∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x))
    (V : ∀ r, K r →ₗᵢ[ℂ] H) (hV : ∀ r x, j (V r x) = U r (j' r x))
    (I : ProperArc) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {M : ℝ} {A : ∀ r, K r →L[ℂ] K r}
    (hA : ∀ r, A r ∈ evenAlgebra (c' r) (j' r) (majoranaSitesIn r I)) (hM : ∀ r, ‖A r‖ ≤ M)
    {T : H →L[ℂ] H} (hT : ∀ ξ η, Tendsto (fun r ↦
      ⟪adjoint (V r).toContinuousLinearMap ξ, A r (adjoint (V r).toContinuousLinearMap η)⟫_ℂ) l
        (𝓝 ⟪ξ, T η⟫_ℂ)) :
    T ∈ evenAlgebra c j (twoBranchSpace (I : Set (OnePoint ℝ))) := by
  -- Haag duality: it is enough to commute with the algebra of the complementary arc.
  obtain ⟨B, hB, -, hdual, -⟩ := exists_twoBranchNet hc hj
  have hI := hdual I.compl
  rw [I.compl_compl, hB, hB] at hI
  rw [hI]
  refine mem_commutant_of_commute hc hj fun f hf g hg ↦ ?_
  obtain ⟨X, Q, hX, hXQ, hXQ', hQ⟩ := exists_approximants hc hj hc' hj' hUc hV
    (exists_tendsto_majoranaSite_span I.compl hf) (exists_tendsto_majoranaSite_span I.compl hg)
  refine LinearIsometry.commute_of_tendsto_inner_of_intertwine hl
    (tendsto_embedding_adjoint hc hj hc' hj' hUc hV hU exists_tendsto_majoranaRingEmbedding)
    hM hT hXQ hXQ' hQ fun r ↦
      evenAlgebra_commute (hc' r) ((hj' r).apply_mem_range (hc' r)) ?_ _ (hA r) _ (hX r)
  rintro _ ⟨x, hx, hxI, rfl⟩ _ ⟨y, hy, hyI, rfl⟩
  rw [re_inner_majoranaSite hx hy, ite_eq_right]
  rintro rfl
  exact Set.disjoint_left.1 I.disjoint_compl hxI hyI

/-- **The lattice algebras of an arc converge to the algebra of the arc.** Let the even parts `K r`
of the rings with `4 r` sites be embedded by `V r` into the even part `H` of two branches. An
operator `T` on `H` lies in the even algebra of the proper arc `I` if and only if there are
operators `A r` in the even algebras of the sites in `I`, with `‖A r‖ ≤ 2 ‖T‖`, such that
`V r (A r) (V r)†` converges strongly to `T` and the adjoints converge strongly to the adjoint of
`T`. `module: majorana-ring-net.limits` -/
theorem mem_twoBranch_iff_majoranaRingLimit
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    {F' K : ℕ → Type*} [∀ r, NormedAddCommGroup (F' r)] [∀ r, InnerProductSpace ℂ (F' r)]
    [∀ r, CompleteSpace (F' r)] [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
    [∀ r, FiniteDimensional ℂ (K r)] [∀ r, CompleteSpace (K r)]
    {c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)} {Ω' : ∀ r, F' r}
    {j' : ∀ r, K r →ₗᵢ[ℂ] F' r} (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
    (U : ∀ r, F' r →ₗᵢ[ℂ] F) (hU : ∀ r, U r (Ω' r) = Ω)
    (hUc : ∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x))
    (V : ∀ r, K r →ₗᵢ[ℂ] H) (hV : ∀ r x, j (V r x) = U r (j' r x))
    (I : ProperArc) (T : H →L[ℂ] H) :
    T ∈ evenAlgebra c j (twoBranchSpace (I : Set (OnePoint ℝ))) ↔
      ∃ A : ∀ r, K r →L[ℂ] K r, (∀ r, A r ∈ evenAlgebra (c' r) (j' r) (majoranaSitesIn r I)) ∧
        (∀ r, ‖A r‖ ≤ 2 * ‖T‖) ∧
        (∀ ξ, Tendsto (fun r ↦ V r (A r (adjoint (V r).toContinuousLinearMap ξ))) atTop
          (𝓝 (T ξ))) ∧
        ∀ ξ, Tendsto (fun r ↦ V r (adjoint (A r) (adjoint (V r).toContinuousLinearMap ξ))) atTop
          (𝓝 (adjoint T ξ)) := by
  refine ⟨fun hT ↦ ?_, fun ⟨A, hA, hM, hlim, _⟩ ↦ ?_⟩
  · have hV₁ := tendsto_embedding_adjoint hc hj hc' hj' hUc hV hU
      exists_tendsto_majoranaRingEmbedding
    have : TopologicalSpace.SeparableSpace H := separableSpace_of_tendsto fun ξ ↦ ⟨_, hV₁ ξ⟩
    refine LinearIsometry.exists_seq_norm_le_two_mul_tendsto hV₁
      (fun r ↦ (evenAlgebra (c' r) (j' r) (majoranaSitesIn r I)).toStarSubalgebra) ?_
      (mem_centralizer_centralizer hc hj hT)
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact exists_approximants hc hj hc' hj' hUc hV (exists_tendsto_majoranaSite_span I hf)
      (exists_tendsto_majoranaSite_span I hg)
  · refine mem_twoBranch_of_weakLimit hc hj hc' hj' U hU hUc V hV I le_rfl hA hM fun ξ η ↦ ?_
    simp only [adjoint_inner_left]
    exact tendsto_const_nhds.inner (hlim η)

end CftAnyons
