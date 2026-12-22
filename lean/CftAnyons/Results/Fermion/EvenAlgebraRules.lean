/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
import CftAnyons.Defs.FieldAnnihilation
import CftAnyons.ForMathlib.CentralizerImage
import CftAnyons.ForMathlib.InvariantAdjoin
import CftAnyons.ForMathlib.VonNeumannAlgebra
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# Rules of the even algebras

Let `(c, Ω)` be a Fock representation of `h` on `F` and `j : H → F` an isometry whose range is
invariant under all products `c f * c g`. This holds for an even part of `(c, Ω)` and for an
isometry onto its orthogonal complement. The even algebra of a set `V` of one-particle vectors is
the von Neumann algebra on `H` that the operators `j† (c f) (c g) j`, `f, g ∈ V`, generate.

## Main results

* `CftAnyons.generator_mem_evenAlgebra`, `CftAnyons.evenAlgebra_le`: the even algebra is the least
  von Neumann algebra with the generators.
* `CftAnyons.IsEvenPart.range_subset`: a closed subspace that contains the vacuum and is invariant
  under the products of two fields contains the even part.
* `CftAnyons.IsEvenPart.apply_mem_range`, `CftAnyons.IsEvenPart.apply_mem_range_of_orthogonal`:
  invariance of the even and of the odd part.
* `CftAnyons.mem_evenAlgebra_commutant_iff`: the commutant is tested on the generators.
* `CftAnyons.evenAlgebra_mono`, `CftAnyons.evenAlgebra_commute`: isotony and locality.
* `CftAnyons.dense_evenAlgebra_vacuum`: the vacuum is cyclic if the complex span of `V` is dense.
* `CftAnyons.image_evenAlgebra`: covariance.
* `CftAnyons.mem_evenAlgebra_union_commutant`: the even algebra of a union.
-/

@[expose] public section

open ContinuousLinearMap Submodule
open scoped Pointwise

namespace CftAnyons

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Generators -/

section generators

variable {c : h →ₗ[ℝ] (F →L[ℂ] F)} {j : H →ₗᵢ[ℂ] F}

private theorem adjoint_apply_self (j : H →ₗᵢ[ℂ] F) (x : H) :
    adjoint j.toContinuousLinearMap (j x) = x :=
  DFunLike.congr_fun (j.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp j.norm_map) x

private theorem coe_evenAlgebra (c : h →ₗ[ℝ] (F →L[ℂ] F)) (j : H →ₗᵢ[ℂ] F) (V : Set h) :
    letI G := {T : H →L[ℂ] H | ∃ f ∈ V, ∃ g ∈ V,
      T = adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap}
    (evenAlgebra c j V : Set (H →L[ℂ] H)) = (G ∪ star G).centralizer.centralizer :=
  StarSubalgebra.coe_centralizer_centralizer ℂ _

/-- The even algebra contains its generators. `db: even-algebra` -/
theorem generator_mem_evenAlgebra (c : h →ₗ[ℝ] (F →L[ℂ] F)) (j : H →ₗᵢ[ℂ] F) {V : Set h} {f g : h}
    (hf : f ∈ V) (hg : g ∈ V) :
    adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap ∈
      evenAlgebra c j V := by
  rw [← SetLike.mem_coe, coe_evenAlgebra]
  exact Set.subset_centralizer_centralizer (.inl ⟨f, hf, g, hg, rfl⟩)

/-- A von Neumann algebra that contains the generators contains the even algebra.
`db: even-algebra` -/
theorem evenAlgebra_le {V : Set h} {N : VonNeumannAlgebra H}
    (hN : ∀ f ∈ V, ∀ g ∈ V,
      adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap ∈ N) :
    evenAlgebra c j V ≤ N := by
  rw [← SetLike.coe_subset_coe, coe_evenAlgebra, ← N.centralizer_centralizer]
  refine Set.centralizer_centralizer_subset ?_
  rw [N.centralizer_centralizer]
  rintro T (⟨f, hf, g, hg, rfl⟩ | ⟨f, hf, g, hg, hT⟩)
  · exact hN f hf g hg
  · exact star_star T ▸ hT ▸ star_mem (hN f hf g hg)

/-- If the range of `j` is invariant under the products of two fields, then the generators are the
restrictions of these products. `module: even-algebra-rules.generator` -/
theorem apply_adjoint_generator (hj : ∀ f g x, c f (c g (j x)) ∈ Set.range j) (f g : h) (x : H) :
    j (adjoint j.toContinuousLinearMap (c f (c g (j x)))) = c f (c g (j x)) := by
  obtain ⟨y, hy⟩ := hj f g x
  rw [← hy, adjoint_apply_self]

/-- An operator lies in the commutant of the even algebra if it commutes with all restrictions
of the products of two fields to the range of `j`. -/
private theorem mem_commutant_iff_exists (hc : ∀ f, IsSelfAdjoint (c f)) {V : Set h}
    (hj : ∀ f g x, c f (c g (j x)) ∈ Set.range j) {T : H →L[ℂ] H} :
    T ∈ (evenAlgebra c j V).commutant ↔
      ∀ f ∈ V, ∀ g ∈ V, ∃ X : H →L[ℂ] H, (∀ x, c f (c g (j x)) = j (X x)) ∧ X * T = T * X := by
  have hgen (f g : h) (X : H →L[ℂ] H) (hX : ∀ x, c f (c g (j x)) = j (X x)) :
      adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap = X :=
    ContinuousLinearMap.ext fun x ↦
      (congrArg (adjoint j.toContinuousLinearMap) (hX x)).trans (adjoint_apply_self j _)
  refine ⟨fun hT f hf g hg ↦ ⟨_, fun x ↦ (apply_adjoint_generator hj f g x).symm,
    VonNeumannAlgebra.mem_commutant_iff.mp hT _ (generator_mem_evenAlgebra c j hf hg)⟩,
    fun hT ↦ ?_⟩
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant, coe_evenAlgebra,
    Set.centralizer_centralizer_centralizer]
  rintro S (⟨f, hf, g, hg, rfl⟩ | ⟨f, hf, g, hg, hS⟩)
  · obtain ⟨X, hX, hXT⟩ := hT f hf g hg
    rwa [hgen f g X hX]
  · obtain ⟨X, hX, hXT⟩ := hT g hg f hf
    have : S = adjoint j.toContinuousLinearMap ∘L (c g * c f) ∘L j.toContinuousLinearMap := by
      rw [← star_star S, hS, star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint,
        ← star_eq_adjoint (c f * c g), star_mul, (hc f).star_eq, (hc g).star_eq]
      rfl
    rwa [this, hgen g f X hX]

/-- An operator lies in the commutant of the even algebra of `V` if and only if it commutes with the
generators. `module: even-algebra-rules.commutant` -/
theorem mem_evenAlgebra_commutant_iff {Ω : F} (hc : IsFockRep c Ω)
    (hj : ∀ f g x, c f (c g (j x)) ∈ Set.range j) (V : Set h) (T : H →L[ℂ] H) :
    T ∈ (evenAlgebra c j V).commutant ↔
      ∀ f ∈ V, ∀ g ∈ V, ∀ x,
        c f (c g (j (T x))) = j (T (adjoint j.toContinuousLinearMap (c f (c g (j x))))) := by
  rw [mem_commutant_iff_exists hc.isSelfAdjoint hj]
  refine forall₄_congr fun f _ g _ ↦ ⟨?_, fun hT ↦ ?_⟩
  · rintro ⟨X, hX, hXT⟩ x
    rw [hX, hX, adjoint_apply_self]
    exact congrArg j (DFunLike.congr_fun hXT x)
  · have hX (x : H) := (apply_adjoint_generator hj f g x).symm
    refine ⟨adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap, hX,
      ContinuousLinearMap.ext fun x ↦ j.injective ?_⟩
    exact (hX (T x)).symm.trans (hT x)

end generators

/-! ### Even and odd part -/

section parts

variable {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

omit [CompleteSpace F] [CompleteSpace H] in
/-- A closed subspace that contains the vacuum and is invariant under the products of two field
operators contains the range of the even part. `db: fock-even-part` -/
theorem IsEvenPart.range_subset (hj : IsEvenPart c Ω j) {K : Submodule ℂ F}
    (hK : IsClosed (K : Set F)) (hΩ : Ω ∈ K) (hcK : ∀ f g, ∀ x ∈ K, c f (c g x) ∈ K) :
    Set.range j ⊆ K := by
  refine hj ▸ closure_minimal ?_ hK
  rintro _ ⟨T, hT, rfl⟩
  exact apply_mem_of_mem_adjoin (by rintro _ ⟨f, g, rfl⟩; exact hcK f g) hT Ω hΩ

omit [CompleteSpace F] [CompleteSpace H] in
/-- The vacuum lies in the even part. `db: fock-even-part` -/
theorem IsEvenPart.vacuum_mem_range (hj : IsEvenPart c Ω j) : Ω ∈ Set.range j :=
  hj ▸ subset_closure ⟨1, one_mem _, rfl⟩

/-- The range of an even part is invariant under the products of two field operators.
`module: even-algebra-rules.invariant` -/
theorem IsEvenPart.apply_mem_range (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) (f g : h) (x : H) :
    c f (c g (j x)) ∈ Set.range j := by
  obtain ⟨P, -, -, hP, hPc⟩ := hc.exists_parity
  have hPc' (f x) : P (c f x) = -c f (P x) := DFunLike.congr_fun (hPc f) x
  have hx := (hc.mem_range_iff hj hP hPc (j x)).1.mp ⟨x, rfl⟩
  exact (hc.mem_range_iff hj hP hPc _).1.mpr (by simp [hPc', hx])

/-- The range of an isometry onto the odd part is invariant under the products of two field
operators, and a field operator exchanges the even and the odd part.
`module: even-algebra-rules.odd_part` -/
theorem IsEvenPart.apply_mem_range_of_orthogonal (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {j₁ : H₁ →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ) (f g : h) (x : H₁) :
    c f (c g (j₁ x)) ∈ Set.range j₁ ∧ c f (j₁ x) ∈ Set.range j ∧
      ∀ y, c f (j y) ∈ Set.range j₁ := by
  obtain ⟨P, -, -, hP, hPc⟩ := hc.exists_parity
  have hPc' (f x) : P (c f x) = -c f (P x) := DFunLike.congr_fun (hPc f) x
  have hodd (y : F) : y ∈ Set.range j₁ ↔ P y = -y := by
    rw [← (hc.mem_range_iff hj hP hPc y).2, ← hj₁]
    rfl
  have hx := (hodd (j₁ x)).mp ⟨x, rfl⟩
  refine ⟨(hodd _).mpr (by simp [hPc', hx]),
    (hc.mem_range_iff hj hP hPc _).1.mpr (by simp [hPc', hx]), fun y ↦ (hodd _).mpr ?_⟩
  rw [hPc', (hc.mem_range_iff hj hP hPc (j y)).1.mp ⟨y, rfl⟩]

end parts

/-! ### Isotony, locality and unions -/

section net

variable {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)

include hc

/-- Isotony: the even algebra grows with the closed real span of the set of one-particle vectors.
`module: even-algebra-rules.mono` -/
theorem evenAlgebra_mono (j : H →ₗᵢ[ℂ] F) {V W : Set h}
    (hVW : V ⊆ closure (Submodule.span ℝ W : Set h)) : evenAlgebra c j V ≤ evenAlgebra c j W := by
  set N := evenAlgebra c j W
  have hcont := continuous_field hc.isSelfAdjoint hc.mul_self
  -- a continuous real-linear map into the operators that maps `W` into `N` maps `V` into `N`
  have key (L : h →ₗ[ℝ] (H →L[ℂ] H)) (hL : Continuous L) (hLW : ∀ f ∈ W, L f ∈ N) :
      ∀ f ∈ V, L f ∈ N := fun f hf ↦
    closure_minimal (span_le (p := (N.toSubalgebra.toSubmodule.restrictScalars ℝ).comap L).mpr hLW)
      (N.isClosed.preimage hL) (hVW hf)
  let B (f g : h) : H →L[ℂ] H :=
    adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap
  have h₁ : ∀ g ∈ W, ∀ f ∈ V, B f g ∈ N := fun g hg ↦ key
    { toFun f := B f g
      map_add' f f' := by ext x; simp [B]
      map_smul' r f := by ext x; simp [B] }
    (continuous_const.clm_comp ((hcont.mul continuous_const).clm_comp continuous_const))
    fun f hf ↦ generator_mem_evenAlgebra c j hf hg
  refine evenAlgebra_le fun f hf ↦ key
    { toFun g := B f g
      map_add' g g' := by ext x; simp [B]
      map_smul' r g := by ext x; simp [B] }
    (continuous_const.clm_comp ((continuous_const.mul hcont).clm_comp continuous_const))
    fun g hg ↦ h₁ g hg f hf

variable {j : H →ₗᵢ[ℂ] F} (hj : ∀ f g x, c f (c g (j x)) ∈ Set.range j)

include hj

/-- Locality: the even algebras of real orthogonal sets commute.
`module: even-algebra-rules.commute` -/
theorem evenAlgebra_commute {V W : Set h} (hVW : ∀ f ∈ V, ∀ g ∈ W, (inner ℂ f g).re = 0) :
    ∀ a ∈ evenAlgebra c j V, ∀ b ∈ evenAlgebra c j W, Commute a b := by
  have hanti {f g : h} (hf : f ∈ V) (hg : g ∈ W) (x : F) : c f (c g x) = -c g (c f x) := by
    have := hc.anticomm f g
    rw [hVW f hf g hg, mul_zero, Complex.ofReal_zero, zero_smul] at this
    exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun this x)
  have hle : evenAlgebra c j W ≤ (evenAlgebra c j V).commutant := by
    refine evenAlgebra_le fun f' hf' g' hg' ↦
      (mem_evenAlgebra_commutant_iff hc hj V _).mpr fun f hf g hg x ↦ ?_
    have hG (y : H) := apply_adjoint_generator hj f' g' y
    refine (congrArg (fun y ↦ c f (c g y)) (hG x)).trans (Eq.trans ?_ (hG _).symm)
    rw [apply_adjoint_generator hj f g, hanti hg hf', hanti hg hg', map_neg, map_neg, map_neg,
      neg_neg, hanti hf hf', hanti hf hg', map_neg, neg_neg]
  exact fun a ha b hb ↦ VonNeumannAlgebra.mem_commutant_iff.mp (hle hb) a ha

/-- An operator that commutes with the even algebras of `V` and of `W` and with one product of a
unit vector of `V` and a unit vector of `W` commutes with the even algebra of `V ∪ W`.
`module: even-algebra-rules.join` -/
theorem mem_evenAlgebra_union_commutant {V W : Set h} {f₀ g₀ : h}
    (hf₀ : f₀ ∈ V) (hg₀ : g₀ ∈ W) (hf : ‖f₀‖ = 1) (hg : ‖g₀‖ = 1) {T : H →L[ℂ] H}
    (hV : T ∈ (evenAlgebra c j V).commutant) (hW : T ∈ (evenAlgebra c j W).commutant)
    (hT : ∀ x, c f₀ (c g₀ (j (T x))) =
      j (T (adjoint j.toContinuousLinearMap (c f₀ (c g₀ (j x)))))) :
    T ∈ (evenAlgebra c j (V ∪ W)).commutant := by
  -- `C w` says that `w` restricts to the range of `j` and that the restriction commutes with `T`
  let C (w : F →L[ℂ] F) : Prop := ∃ X : H →L[ℂ] H, (∀ x, w (j x) = j (X x)) ∧ X * T = T * X
  have hmul {w w' : F →L[ℂ] F} : C w → C w' → C (w * w') := by
    rintro ⟨X, hX, hXT⟩ ⟨X', hX', hXT'⟩
    exact ⟨X * X', fun x ↦ by simp [hX, hX'],
      by rw [mul_assoc, hXT', ← mul_assoc, hXT, mul_assoc]⟩
  have hCV := (mem_commutant_iff_exists hc.isSelfAdjoint hj).mp hV
  have hCW := (mem_commutant_iff_exists hc.isSelfAdjoint hj).mp hW
  have hC₀ : C (c f₀ * c g₀) := by
    have hX (x : H) := (apply_adjoint_generator hj f₀ g₀ x).symm
    exact ⟨adjoint j.toContinuousLinearMap ∘L (c f₀ * c g₀) ∘L j.toContinuousLinearMap, hX,
      ContinuousLinearMap.ext fun x ↦ j.injective ((hX (T x)).symm.trans (hT x))⟩
  have hsq {f : h} (hf : ‖f‖ = 1) : c f * c f = 1 := by simp [hc.mul_self, hf]
  have hVW {f g : h} (hfV : f ∈ V) (hgW : g ∈ W) : C (c f * c g) := by
    have : c f * c g = (c f * c f₀) * (c f₀ * c g₀) * (c g₀ * c g) := by
      calc c f * c g = c f * (c f₀ * c f₀) * (c g₀ * c g₀) * c g := by
            rw [hsq hf, hsq hg, mul_one, mul_one]
        _ = _ := by simp only [mul_assoc]
    exact this ▸ hmul (hmul (hCV f hfV f₀ hf₀) hC₀) (hCW g₀ hg₀ g hgW)
  refine (mem_commutant_iff_exists hc.isSelfAdjoint hj).mpr ?_
  rintro f (hf' | hf') g (hg' | hg')
  · exact hCV f hf' g hg'
  · exact hVW hf' hg'
  · obtain ⟨X, hX, hXT⟩ := hVW hg' hf'
    refine ⟨((2 * (inner ℂ f g).re : ℝ) : ℂ) • 1 - X, fun x ↦ ?_, by
      rw [sub_mul, mul_sub, hXT]; simp⟩
    have := DFunLike.congr_fun (eq_sub_of_add_eq (hc.anticomm f g)) (j x)
    refine this.trans ?_
    rw [sub_apply, hX, sub_apply, map_sub]
    simp
  · exact hCW f hf' g hg'

end net

/-! ### Cyclicity of the vacuum -/

section cyclic

variable {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)

/-- The closed span of the words `c v₁ ⋯ c vₛ Ω` of vectors of `V` whose length `s` has the parity
of `r`. -/
private noncomputable def paritySpan (c : h →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (V : Set h) (r : ℕ) :
    Submodule ℂ F :=
  (span ℂ {x | ∃ l : List h, (∀ v ∈ l, v ∈ V) ∧ l.length % 2 = r % 2 ∧
    (l.map c).prod Ω = x}).topologicalClosure

omit [CompleteSpace F] in
private theorem word_mem_paritySpan {V : Set h} {l : List h} (hl : ∀ v ∈ l, v ∈ V) {r : ℕ}
    (hr : l.length % 2 = r % 2) : (l.map c).prod Ω ∈ paritySpan c Ω V r :=
  le_topologicalClosure _ (subset_span ⟨l, hl, hr, rfl⟩)

omit [CompleteSpace F] in
private theorem paritySpan_add_two (V : Set h) (r : ℕ) :
    paritySpan c Ω V (r + 2) = paritySpan c Ω V r := by
  simp [paritySpan]

omit [CompleteSpace F] in
/-- A field operator maps the closed span of one parity into that of the other if it does so on
words. -/
private theorem apply_mem_paritySpan {V : Set h} {f : h}
    (hf : ∀ l : List h, (∀ v ∈ l, v ∈ V) → c f ((l.map c).prod Ω) ∈ paritySpan c Ω V (l.length + 1))
    (r : ℕ) : ∀ x ∈ paritySpan c Ω V r, c f x ∈ paritySpan c Ω V (r + 1) := by
  refine fun x hx ↦ closure_minimal (t := c f ⁻¹' (paritySpan c Ω V (r + 1))) ?_
    ((isClosed_topologicalClosure _).preimage (c f).continuous) hx
  refine span_le (p := (paritySpan c Ω V (r + 1)).comap (c f).toLinearMap).mpr ?_
  rintro _ ⟨l, hl, hr, rfl⟩
  have h : paritySpan c Ω V (r + 1) = paritySpan c Ω V (l.length + 1) := by
    simp only [paritySpan, Nat.add_mod r 1, Nat.add_mod l.length 1, hr]
  exact h ▸ hf l hl

include hc

private theorem field_mem_paritySpan {V : Set h} (hV : Dense (span ℂ V : Set h)) (f : h) (r : ℕ) :
    ∀ x ∈ paritySpan c Ω V r, c f x ∈ paritySpan c Ω V (r + 1) := by
  have hcont := continuous_field hc.isSelfAdjoint hc.mul_self
  have hVX : ∀ v ∈ V, ∀ r, ∀ x ∈ paritySpan c Ω V r, c v x ∈ paritySpan c Ω V (r + 1) :=
    fun v hv ↦ apply_mem_paritySpan fun l hl ↦
      word_mem_paritySpan (l := v :: l) (by simpa [hv] using hl) rfl
  -- on the vacuum the field is complex linear
  have hΩ (f : h) : c f Ω ∈ paritySpan c Ω V 1 := by
    have h₁ : ∀ f ∈ span ℂ V, c f Ω ∈ paritySpan c Ω V 1 := fun f hf ↦ by
      rw [← hc.fieldCreation_vacuum]
      induction hf using span_induction with
      | mem v hv =>
        rw [hc.fieldCreation_vacuum]
        exact word_mem_paritySpan (l := [v]) (by simpa) rfl
      | zero => simp
      | add f g _ _ hf hg => simpa using add_mem hf hg
      | smul z f _ hf => simpa using smul_mem _ z hf
    exact closure_minimal (fun f hf ↦ h₁ f hf) ((isClosed_topologicalClosure _).preimage
      (hcont.clm_apply continuous_const)) (hV f)
  refine apply_mem_paritySpan (fun l hl ↦ ?_) r
  induction l with
  | nil => simpa using hΩ f
  | cons v l ih =>
    have hl' : ∀ w ∈ l, w ∈ V := fun w hw ↦ hl w (List.mem_cons_of_mem v hw)
    have h₁ := DFunLike.congr_fun (eq_sub_of_add_eq (hc.anticomm f v)) ((l.map c).prod Ω)
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    refine h₁ ▸ sub_mem ?_ ?_
    · refine smul_mem _ _ (word_mem_paritySpan hl' ?_)
      simp [Nat.add_assoc]
    · exact hVX v (hl v List.mem_cons_self) _ _ (ih hl')

/-- The vacuum is cyclic for the even algebra of a set with dense complex span.
`module: even-algebra-rules.cyclic` -/
theorem dense_evenAlgebra_vacuum {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {V : Set h}
    (hV : Dense (Submodule.span ℂ V : Set h)) {ω : H} (hω : j ω = Ω) :
    Dense ((fun a : H →L[ℂ] H ↦ a ω) '' (evenAlgebra c j V : Set (H →L[ℂ] H))) := by
  -- the even words of `V` are values of the even algebra on the vacuum
  have hword : ∀ l : List h, (∀ v ∈ l, v ∈ V) → l.length % 2 = 0 →
      ∃ a ∈ evenAlgebra c j V, j (a ω) = (l.map c).prod Ω := by
    intro l
    induction l using List.twoStepInduction with
    | nil => exact fun _ _ ↦ ⟨1, one_mem _, by simpa⟩
    | singleton v => simp
    | cons_cons v w l ih _ =>
      intro hl hr
      obtain ⟨a, ha, hal⟩ := ih (fun x hx ↦ hl x (by simp [hx])) (by simpa [Nat.add_assoc] using hr)
      refine ⟨_, mul_mem (generator_mem_evenAlgebra c j (hl v (by simp)) (hl w (by simp))) ha, ?_⟩
      refine (apply_adjoint_generator (hj.apply_mem_range hc) v w (a ω)).trans ?_
      simp [hal]
  let Y : Submodule ℂ F := (evenAlgebra c j V).toSubalgebra.toSubmodule.map
    (j.toLinearMap ∘ₗ (ContinuousLinearMap.apply ℂ H ω).toLinearMap)
  have hXY : paritySpan c Ω V 0 ≤ Y.topologicalClosure := by
    refine topologicalClosure_mono (span_le.mpr ?_)
    rintro _ ⟨l, hl, hr, rfl⟩
    obtain ⟨a, ha, hal⟩ := hword l hl hr
    exact ⟨a, ha, hal⟩
  have hjX : Set.range j ⊆ paritySpan c Ω V 0 :=
    hj.range_subset (isClosed_topologicalClosure _) (word_mem_paritySpan (l := []) (by simp) rfl)
      fun f g x hx ↦ paritySpan_add_two (c := c) (Ω := Ω) V 0 ▸
        field_mem_paritySpan hc hV f 1 _ (field_mem_paritySpan hc hV g 0 x hx)
  intro x
  rw [j.isometry.isEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_image]
  exact hXY (hjX ⟨x, rfl⟩)

end cyclic

/-! ### Covariance -/

/-- Covariance: a unitary that implements a map `R` of the one-particle spaces and is compatible
with the isometries `j` and `j₂` maps the even algebra of `W` onto that of `R '' W`.
`module: even-algebra-rules.covariance` -/
theorem image_evenAlgebra {h₂ F₂ H₂ : Type*} [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)}
    {j : H →ₗᵢ[ℂ] F} {j₂ : H₂ →ₗᵢ[ℂ] F₂}
    {R : h → h₂} (U : F ≃ₗᵢ[ℂ] F₂) (hU : ∀ f x, U (c f x) = c₂ (R f) (U x))
    (V : H ≃ₗᵢ[ℂ] H₂) (hV : ∀ x, j₂ (V x) = U (j x)) (W : Set h) :
    V.conjStarAlgEquiv '' (evenAlgebra c j W : Set (H →L[ℂ] H)) =
      (evenAlgebra c₂ j₂ (R '' W) : Set (H₂ →L[ℂ] H₂)) := by
  let α := V.conjStarAlgEquiv
  -- `V` maps generators to generators
  have hgen (f g : h) :
      α (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) =
        adjoint j₂.toContinuousLinearMap ∘L (c₂ (R f) * c₂ (R g)) ∘L
          j₂.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_
    obtain ⟨x, rfl⟩ := V.surjective y
    obtain ⟨w, rfl⟩ := V.surjective z
    change inner ℂ (V w) (V (adjoint j.toContinuousLinearMap (c f (c g (j (V.symm (V x))))))) =
      inner ℂ (V w) (adjoint j₂.toContinuousLinearMap (c₂ (R f) (c₂ (R g) (j₂ (V x)))))
    rw [V.inner_map_map, V.symm_apply_apply, adjoint_inner_right, adjoint_inner_right]
    change _ = inner ℂ (j₂ (V w)) _
    rw [hV, hV, ← hU, ← hU, U.inner_map_map]
    rfl
  have hα (S : Set (H →L[ℂ] H)) : α '' S.centralizer = (α '' S).centralizer :=
    Set.image_centralizer α.toMulEquiv S
  have himage : α '' {T | ∃ f ∈ W, ∃ g ∈ W,
      T = adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap} =
      {T | ∃ f ∈ R '' W, ∃ g ∈ R '' W, T = adjoint j₂.toContinuousLinearMap ∘L (c₂ f * c₂ g) ∘L
        j₂.toContinuousLinearMap} := by
    ext T
    constructor
    · rintro ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
      exact ⟨R f, ⟨f, hf, rfl⟩, R g, ⟨g, hg, rfl⟩, hgen f g⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, hf, g, hg, rfl⟩, hgen f g⟩
  rw [coe_evenAlgebra, coe_evenAlgebra, ← himage, hα, hα, Set.image_union]
  congr 3
  ext T
  rw [Set.mem_star]
  exact ⟨fun ⟨S, hS, hT⟩ ↦ ⟨star S, hS, by rw [map_star, ← hT]⟩,
    fun ⟨S, hS, hT⟩ ↦ ⟨star S, by simpa using hS, by
      rw [← star_star T, ← hT]; exact map_star α S⟩⟩

end CftAnyons
