/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.ZMod.Basic

/-! # Word spaces, supports and shifts of bin operators -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology
open ContinuousLinearMap Filter

namespace CftAnyons

section Bins

variable {ι β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open scoped Classical in
/-- An operator on a space with a Hilbert basis of words `w : ι → β` (one letter per bin) acts
only on the bins in `A`: its matrix element between two words vanishes unless the words agree off
`A`, and then depends only on their letters in `A`. This is `o ⊗ 1` for an operator `o` on the bins
of `A`. `db: bin-support` -/
def IsBinSupportedOn (b : HilbertBasis (ι → β) ℂ E) (A : Set ι) (O : E →L[ℂ] E) : Prop :=
  ∃ f : (A → β) → (A → β) → ℂ, ∀ w w' : ι → β,
    ⟪b w, O (b w')⟫_ℂ = if ∀ i ∉ A, w i = w' i then f (fun i ↦ w i) (fun i ↦ w' i) else 0

/-- The cyclic shift of the bins of a ring of `n` bins: the letter of bin `i` moves to bin
`i + 1`. `db: bin-shift` -/
def IsBinShift {n : ℕ} (b : HilbertBasis (ZMod n → β) ℂ E) (S : E →L[ℂ] E) : Prop :=
  ∀ w : ZMod n → β, S (b w) = b fun i ↦ w (i - 1)

end Bins

/-- The space of words of length `n` with `d` letters. `db: spin-word-space` -/
abbrev SpinWords (n d : ℕ) := EuclideanSpace ℂ (ZMod n → Fin d)

/-- The indicator functions of the individual spin words. `db: spin-word-basis` -/
noncomputable abbrev spinWordBasis (n d : ℕ) [NeZero n] :
    HilbertBasis (ZMod n → Fin d) ℂ (SpinWords n d) :=
  (EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toHilbertBasis


section Support
variable {ι β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {b : HilbertBasis (ι → β) ℂ E} {A B : Set ι} {O : E →L[ℂ] E}

omit [CompleteSpace E] in
/-- Enlarging the allowed bins preserves support. `db: bin-support` -/
theorem IsBinSupportedOn.mono (h : IsBinSupportedOn b A O) (hAB : A ⊆ B) :
    IsBinSupportedOn b B O := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨fun u v ↦ if ∀ i : B, (↑i : ι) ∉ A → u i = v i then
    f (fun i ↦ u ⟨i, hAB i.property⟩) (fun i ↦ v ⟨i, hAB i.property⟩) else 0, ?_⟩
  intro u v
  rw [hf]
  by_cases hB : ∀ i ∉ B, u i = v i
  · rw [ite_eq_left hB]
    have he : (∀ i ∉ A, u i = v i) ↔ ∀ i : B, (↑i : ι) ∉ A → u i = v i := by
      refine ⟨fun h i hi ↦ h i hi, fun h i hi ↦ ?_⟩
      by_cases hiB : i ∈ B
      · exact h ⟨i, hiB⟩ hi
      · exact hB i hiB
    rw [he]
  · rw [ite_eq_right hB, ite_eq_right (fun h ↦ hB (fun i hi ↦ h i (fun ha ↦ hi (hAB ha))))]

/-- Adjoints preserve support. `db: bin-support` -/
theorem IsBinSupportedOn.adjoint (h : IsBinSupportedOn b A O) : IsBinSupportedOn b A (O†) := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨fun u v ↦ star (f v u), fun u v ↦ ?_⟩
  rw [← inner_conj_symm, adjoint_inner_left, hf]
  by_cases h : ∀ i ∉ A, u i = v i
  · rw [ite_eq_left h, ite_eq_left (fun i hi ↦ (h i hi).symm)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun he ↦ h (fun i hi ↦ (he i hi).symm)), map_zero]

omit [CompleteSpace E] in
/-- Scalar operators are supported on every set of bins. `db: bin-support` -/
theorem IsBinSupportedOn.scalar (z : ℂ) : IsBinSupportedOn b A (z • 1) := by
  classical
  refine ⟨fun u v ↦ if u = v then z else 0, ?_⟩
  intro u v
  rw [smul_apply]
  change ⟪b u, z • b v⟫_ℂ = _
  rw [inner_smul_right]
  rw [orthonormal_iff_ite.mp b.orthonormal]
  by_cases huv : u = v
  · subst v
    simp
  by_cases h : ∀ i ∉ A, u i = v i
  · have hne : (fun i : A ↦ u i) ≠ fun i : A ↦ v i := by
      intro he
      apply huv
      funext i
      by_cases hi : i ∈ A
      · exact congrFun he ⟨i, hi⟩
      · exact h i hi
    simp [huv, hne]
  · simp [huv, h]

omit [CompleteSpace E] in
/-- Operators agreeing on the word basis are equal. `db: bin-support` -/
theorem wordBasis_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U V : E →L[ℂ] F} (h : ∀ w, U (b w) = V (b w)) : U = V := by
  ext x
  have hU := (b.hasSum_repr x).mapL U
  have hV := (b.hasSum_repr x).mapL V
  simp only [map_smul] at hU hV
  simp only [h] at hU
  exact hU.unique hV

omit [CompleteSpace E] in
/-- Matrix coefficients determine operators on word spaces. `db: bin-support` -/
theorem wordBasis_matrix_ext {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {γ : Type*} (e : HilbertBasis γ ℂ F) {U V : E →L[ℂ] F}
    (h : ∀ v w, ⟪e v, U (b w)⟫_ℂ = ⟪e v, V (b w)⟫_ℂ) : U = V := by
  apply wordBasis_ext (b := b)
  intro w
  apply e.repr.injective
  ext v
  simpa only [e.repr_apply_apply] using h v w

open Classical in
private theorem disjoint_matrix_product {U V : E →L[ℂ] E} (hAB : Disjoint A B)
    {f : (A → β) → (A → β) → ℂ} {g : (B → β) → (B → β) → ℂ}
    (hf : ∀ u v : ι → β, ⟪b u, U (b v)⟫_ℂ =
      if ∀ i ∉ A, u i = v i then f (fun i ↦ u i) (fun i ↦ v i) else 0)
    (hg : ∀ u v : ι → β, ⟪b u, V (b v)⟫_ℂ =
      if ∀ i ∉ B, u i = v i then g (fun i ↦ u i) (fun i ↦ v i) else 0)
    (u v : ι → β) :
    ⟪b u, (U ∘L V) (b v)⟫_ℂ =
      if ∀ i ∉ A ∪ B, u i = v i then
        f (fun i ↦ u i) (fun i ↦ v i) * g (fun i ↦ u i) (fun i ↦ v i) else 0 := by
  classical
  let w : ι → β := fun i ↦ if i ∈ A then v i else u i
  simp only [comp_apply]
  rw [← adjoint_inner_left U, ← b.tsum_inner_mul_inner]
  simp only [adjoint_inner_left, hf, hg]
  rw [tsum_eq_single w]
  · have huw : ∀ i ∉ A, u i = w i := by
      intro i hi
      simp [w, hi]
    have hwv : (∀ i ∉ B, w i = v i) ↔ ∀ i ∉ A ∪ B, u i = v i := by
      constructor
      · intro h i hi
        have hn := show i ∉ A ∧ i ∉ B from not_or.mp hi
        simpa [w, hn.1] using h i hn.2
      · intro h i hi
        by_cases ha : i ∈ A
        · simp [w, ha]
        · simpa [w, ha] using h i (not_or.mpr ⟨ha, hi⟩)
    have hwa : (fun i : A ↦ w i) = fun i : A ↦ v i := by
      funext i
      simp [w, i.property]
    have hwb : (fun i : B ↦ w i) = fun i : B ↦ u i := by
      funext i
      exact ite_eq_right (fun ha ↦ Set.disjoint_left.mp hAB ha i.property)
    rw [ite_eq_left huw, hwv, hwa, hwb]
    split <;> simp
  · intro j hj
    by_cases h₁ : ∀ i ∉ A, u i = j i
    · by_cases h₂ : ∀ i ∉ B, j i = v i
      · exfalso
        apply hj
        funext i
        by_cases ha : i ∈ A
        · have hb : i ∉ B := fun hb ↦ Set.disjoint_left.mp hAB ha hb
          simpa [w, ha] using h₂ i hb
        · simpa [w, ha] using (h₁ i ha).symm
      · simp [h₂]
    · simp [h₁]

/-- Operators supported on disjoint bins commute. `db: bin-support` -/
theorem IsBinSupportedOn.commute {U V : E →L[ℂ] E} (hAB : Disjoint A B)
    (hU : IsBinSupportedOn b A U) (hV : IsBinSupportedOn b B V) : Commute U V := by
  obtain ⟨f, hf⟩ := hU
  obtain ⟨g, hg⟩ := hV
  change U ∘L V = V ∘L U
  refine wordBasis_matrix_ext (b := b) b ?_
  intro u v
  rw [disjoint_matrix_product hAB hf hg, disjoint_matrix_product hAB.symm hg hf,
    Set.union_comm B A, mul_comm]

end Support

section Shift
variable {n : ℕ} {β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {b : HilbertBasis (ZMod n → β) ℂ E} {S : E →L[ℂ] E}

/-- The adjoint shifts letters backwards by one bin. `db: bin-shift` -/
theorem IsBinShift.adjoint_apply (hS : IsBinShift b S) (v : ZMod n → β) :
    (S†) (b v) = b (fun i ↦ v (i + 1)) := by
  classical
  apply b.repr.injective
  ext w
  simp only [b.repr_apply_apply, adjoint_inner_right, hS w, orthonormal_iff_ite.mp b.orthonormal]
  have he : (fun i ↦ w (i - 1)) = v ↔ w = fun i ↦ v (i + 1) := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (i + 1)
    · intro h
      funext i
      simpa using congrFun h (i - 1)
  simp [he]


/-- The adjoint of the shift is a left inverse. `db: bin-shift` -/
theorem IsBinShift.adjoint_comp (hS : IsBinShift b S) : (S†) ∘L S = 1 := by
  apply wordBasis_ext (b := b)
  intro w
  simp only [comp_apply, hS w, IsBinShift.adjoint_apply hS]
  exact congrArg b (funext fun i ↦ by simp)

/-- The adjoint of the shift is a right inverse. `db: bin-shift` -/
theorem IsBinShift.comp_adjoint (hS : IsBinShift b S) : S ∘L (S†) = 1 := by
  apply wordBasis_ext (b := b)
  intro w
  simp only [comp_apply, hS _, IsBinShift.adjoint_apply hS]
  exact congrArg b (funext fun i ↦ by simp)

/-- Conjugation by the shift advances each supported bin by one. `db: bin-shift` -/
theorem IsBinShift.conj_support (hS : IsBinShift b S) {A : Set (ZMod n)} {O : E →L[ℂ] E}
    (hO : IsBinSupportedOn b A O) :
    IsBinSupportedOn b {i | i - 1 ∈ A} (S ∘L O ∘L S†) := by
  classical
  obtain ⟨f, hf⟩ := hO
  refine ⟨fun u v ↦ f (fun i ↦ u ⟨i + 1, by simp⟩)
    (fun i ↦ v ⟨i + 1, by simp⟩), fun u v ↦ ?_⟩
  simp only [comp_apply, ← adjoint_inner_left S, IsBinShift.adjoint_apply hS]
  rw [hf]
  have he : (∀ i ∉ A, u (i + 1) = v (i + 1)) ↔
      ∀ i ∉ {i | i - 1 ∈ A}, u i = v i := by
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ h (i + 1) (by simpa using hi)⟩
    simpa using h (i - 1) hi
  rw [he]

end Shift

section SupportAlgebra

variable {ι β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {b : HilbertBasis (ι → β) ℂ E} {A : Set ι} {O P : E →L[ℂ] E}

omit [CompleteSpace E] in
/-- The identity is supported on every set of bins. `db: bin-support` -/
theorem IsBinSupportedOn.one : IsBinSupportedOn b A 1 := by
  simpa only [one_smul] using (IsBinSupportedOn.scalar (b := b) (A := A) (1 : ℂ))

omit [CompleteSpace E] in
/-- The zero operator is supported on every set of bins. `db: bin-support` -/
theorem IsBinSupportedOn.zero : IsBinSupportedOn b A 0 := by
  simpa only [zero_smul] using (IsBinSupportedOn.scalar (b := b) (A := A) (0 : ℂ))

omit [CompleteSpace E] in
/-- The sum of two operators supported on the same bins has that support. `db: bin-support` -/
theorem IsBinSupportedOn.add (hO : IsBinSupportedOn b A O) (hP : IsBinSupportedOn b A P) :
    IsBinSupportedOn b A (O + P) := by
  classical
  obtain ⟨f, hf⟩ := hO
  obtain ⟨g, hg⟩ := hP
  refine ⟨fun u v ↦ f u v + g u v, fun u v ↦ ?_⟩
  simp only [add_apply, inner_add_right, hf, hg]
  split <;> simp_all

omit [CompleteSpace E] in
/-- Scalar multiplication preserves support. `db: bin-support` -/
theorem IsBinSupportedOn.smul (hO : IsBinSupportedOn b A O) (z : ℂ) :
    IsBinSupportedOn b A (z • O) := by
  classical
  obtain ⟨f, hf⟩ := hO
  refine ⟨fun u v ↦ z * f u v, fun u v ↦ ?_⟩
  simp only [smul_apply, inner_smul_right, hf]
  split <;> simp_all

/-- Composition of two operators supported on the same bins preserves support. `db: bin-support` -/
theorem IsBinSupportedOn.comp (hO : IsBinSupportedOn b A O) (hP : IsBinSupportedOn b A P) :
    IsBinSupportedOn b A (O ∘L P) := by
  classical
  obtain ⟨f, hf⟩ := hO
  obtain ⟨g, hg⟩ := hP
  refine ⟨fun x y ↦ ∑' z : A → β, f x z * g z y, fun u v ↦ ?_⟩
  simp only [comp_apply]
  rw [← adjoint_inner_left O, ← b.tsum_inner_mul_inner]
  simp only [adjoint_inner_left, hf, hg]
  by_cases huv : ∀ i ∉ A, u i = v i
  · rw [ite_eq_left huv]
    let e (z : A → β) (i : ι) : β := if hi : i ∈ A then z ⟨i, hi⟩ else u i
    have hinj : Function.Injective e := by
      intro x y he
      funext i
      simpa [e, i.property] using congrFun he i
    calc
      _ = ∑' z : A → β,
          (if ∀ i ∉ A, u i = e z i then f (fun i ↦ u i) (fun i ↦ e z i) else 0) *
          (if ∀ i ∉ A, e z i = v i then g (fun i ↦ e z i) (fun i ↦ v i) else 0) := by
        symm
        let term (w : ι → β) :=
          (if ∀ i ∉ A, u i = w i then f (fun i ↦ u i) (fun i ↦ w i) else 0) *
          (if ∀ i ∉ A, w i = v i then g (fun i ↦ w i) (fun i ↦ v i) else 0)
        change (∑' z, term (e z)) = ∑' w, term w
        refine hinj.tsum_eq ?_
        intro w hw
        have h : ∀ i ∉ A, u i = w i := by
          by_contra hn
          exact hw (by simp [term, hn])
        refine ⟨fun i ↦ w i, ?_⟩
        funext i
        by_cases hi : i ∈ A
        · simp [e, hi]
        · simpa [e, hi] using h i hi
      _ = _ := by
        congr 1
        funext z
        have he : (fun i : A ↦ e z i) = z := by
          funext i
          simp [e, i.property]
        have hu : ∀ i ∉ A, u i = e z i := fun i hi ↦ by simp [e, hi]
        have hv : ∀ i ∉ A, e z i = v i := fun i hi ↦ (hu i hi).symm.trans (huv i hi)
        rw [ite_eq_left hu, ite_eq_left hv, he]
  · rw [ite_eq_right huv]
    trans ∑' _ : ι → β, (0 : ℂ)
    · apply tsum_congr
      intro w
      by_cases hw : ∀ i ∉ A, u i = w i
      · have hv : ¬ ∀ i ∉ A, w i = v i :=
          fun h ↦ huv fun i hi ↦ (hw i hi).trans (h i hi)
        simp [hv]
      · simp [hw]
    · simp

end SupportAlgebra

section Projection

variable {ι β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Orthogonal projection onto the span of words using only letters from `S`.
`db: alphabet-projection` -/
noncomputable def alphabetProjection (b : HilbertBasis (ι → β) ℂ E) (S : Set β) : E →L[ℂ] E :=
  (Submodule.span ℂ (b '' {w | ∀ i, w i ∈ S})).topologicalClosure.starProjection

/-- The alphabet projection is a star projection. `db: alphabet-projection` -/
theorem isStarProjection_alphabetProjection (b : HilbertBasis (ι → β) ℂ E) (S : Set β) :
    IsStarProjection (alphabetProjection b S) :=
  isStarProjection_starProjection

open Classical in
/-- Alphabet projections keep the allowed words and kill the others. `db: alphabet-projection` -/
theorem alphabetProjection_apply_basis (b : HilbertBasis (ι → β) ℂ E) (S : Set β) (w : ι → β) :
    alphabetProjection b S (b w) = if ∀ i, w i ∈ S then b w else 0 := by
  unfold alphabetProjection
  split_ifs with h
  · apply Submodule.starProjection_eq_self_iff.mpr
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, h, rfl⟩)
  · apply (Submodule.starProjection_apply_eq_zero_iff (K := _)).2
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      rw [orthonormal_iff_ite.mp b.orthonormal, ite_eq_right (by rintro rfl; exact h hv)]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul z x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- A larger alphabet projection acts as the identity before projection to the smaller one.
`db: alphabet-projection` -/
theorem alphabetProjection_comp_of_subset (b : HilbertBasis (ι → β) ℂ E)
    {S T : Set β} (h : S ⊆ T) :
    alphabetProjection b S ∘L alphabetProjection b T = alphabetProjection b S :=
  Submodule.starProjection_comp_starProjection_of_le
    (Submodule.topologicalClosure_mono (Submodule.span_mono
      (Set.image_mono fun _ hw i ↦ h (hw i))))

/-- The alphabet projections on finitely many bins exhaust the word space strongly.
`db: alphabet-projection` -/
theorem tendsto_alphabetProjection [Finite ι] (b : HilbertBasis (ι → β) ℂ E)
    {S : ℕ → Set β} (hS : Monotone S) (hcover : ⋃ k, S k = Set.univ) (x : E) :
    Tendsto (fun k ↦ alphabetProjection b (S k) x) atTop (𝓝 x) := by
  let U (k : ℕ) := (Submodule.span ℂ (b '' {w | ∀ i, w i ∈ S k})).topologicalClosure
  have hU : Monotone U := fun _ _ h ↦ Submodule.topologicalClosure_mono
    (Submodule.span_mono (Set.image_mono fun _ hw i ↦ hS h (hw i)))
  have hb (w : ι → β) : ∃ k, ∀ i, w i ∈ S k := by
    have hc (i : ι) : ∃ k, w i ∈ S k :=
      Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ _)
    choose k hk using hc
    let := Fintype.ofFinite ι
    exact ⟨Finset.univ.sup k, fun i ↦ hS (Finset.le_sup (Finset.mem_univ i)) (hk i)⟩
  apply Submodule.starProjection_tendsto_self U hU x
  rw [← b.dense_span]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  obtain ⟨k, hk⟩ := hb w
  exact le_iSup U k (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, hk, rfl⟩))

end Projection

/-- A bin shift is determined by its action on the word basis. `db: bin-shift` -/
theorem IsBinShift.unique {n : ℕ} {β E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {b : HilbertBasis (ZMod n → β) ℂ E}
    {S T : E →L[ℂ] E} (hS : IsBinShift b S) (hT : IsBinShift b T) : S = T :=
  wordBasis_ext fun w ↦ (hS w).trans (hT w).symm

/-- A common restriction of the alphabet at each bin commutes with the shift.
`db: alphabet-projection` -/
theorem IsBinShift.commute_alphabetProjection {n : ℕ} {β E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {b : HilbertBasis (ZMod n → β) ℂ E} {S : E →L[ℂ] E}
    (hS : IsBinShift b S) (F : Set β) : Commute S (alphabetProjection b F) := by
  change S ∘L _ = _ ∘L S
  apply wordBasis_ext (b := b)
  intro w
  have h : (∀ i, w (i - 1) ∈ F) ↔ ∀ i, w i ∈ F :=
    ⟨fun h i ↦ by simpa using h (i + 1), fun h i ↦ h (i - 1)⟩
  classical
  simp only [comp_apply, hS w, alphabetProjection_apply_basis, h]
  split <;> simp [hS w]

end CftAnyons
