/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FermionModes
public import CftAnyons.Defs.FockModes
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.Virasoro
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import CftAnyons.Results.Fermion.FermionVirasoro
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.MultipletFockVirasoro.Derivative
import CftAnyons.Results.Fermion.MultipletFockVirasoro.Modes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The Virasoro algebra on the Fock space of finitely many real free fermions

Let the Hilbert basis `e (n, i)` of the one-particle space be indexed by the modes `n` of finitely
many real fermions `i : ι`. On the vectors that the modes of high energy of every fermion map to
zero, the sums over the fermions of their quadratic operators satisfy the Virasoro relations with
the central element `N / 2`, where `N` is the number of the fermions. The
eigenvectors of the sum of the operators `L 0` are the common eigenvectors of the second quantised
rotations, for which `e (n, i)` has the energy `n + 1 / 2`.

This is a representation of the Virasoro algebra on the Fock space. It is not a statement on the
central charge of a net.
-/

@[expose] public section

namespace CftAnyons.IsFockRep

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-! ### Words and their energies

Every statement on the eigenvectors of `∑ i, L 0` goes through the words in the creation operators
along the Hilbert basis: a vector has the energy `E` if and only if it is orthogonal to every word
of a different energy. -/

section words

variable {κ : Type*} {e : ℕ × κ → h} {D : Submodule ℂ F} {L : Module.End ℂ D}

/-- The word `a*(e p₁) ⋯ a*(e pₘ) Ω`. -/
private noncomputable def word (c : h →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (e : ℕ × κ → h)
    (l : List (ℕ × κ)) : F :=
  (l.map fun p ↦ fieldCreation c (e p)).prod Ω

/-- Twice the energy of a word. -/
private def energy : List (ℕ × κ) → ℕ
  | [] => 0
  | p :: l => 2 * p.1 + 1 + energy l

omit [CompleteSpace F] in
private theorem word_nil (e : ℕ × κ → h) : word c Ω e [] = Ω := by simp [word]

omit [CompleteSpace F] in
private theorem word_cons (e : ℕ × κ → h) (p : ℕ × κ) (l : List (ℕ × κ)) :
    word c Ω e (p :: l) = fieldCreation c (e p) (word c Ω e l) := by simp [word]

private theorem energy_eq_zero {l : List (ℕ × κ)} (hl : energy l = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons p l => simp [energy] at hl

private theorem energy_eq_one {l : List (ℕ × κ)} (hl : energy l = 1) : ∃ i, l = [(0, i)] := by
  cases l with
  | nil => simp [energy] at hl
  | cons p l =>
    obtain ⟨n, i⟩ := p
    simp only [energy] at hl
    exact ⟨i, by rw [energy_eq_zero (l := l) (by omega), show n = 0 by omega]⟩

/-- The operator `L` on the dense span `D` of the words is symmetric and multiplies every word by
its energy. -/
private structure IsEnergy (c : h →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (e : ℕ × κ → h)
    (L : Module.End ℂ D) : Prop where
  dense : Dense (D : Set F)
  eq_span : D = Submodule.span ℂ (Set.range (word c Ω e))
  symm : ∀ v w : D, inner ℂ (L v) w = inner ℂ v (L w)
  word : ∀ l, ∃ w : D, (w : F) = word c Ω e l ∧ L w = ((energy l : ℂ) / 2) • w

namespace IsEnergy

omit [CompleteSpace F] in
/-- A vector that is orthogonal to all words is zero. -/
private theorem eq_zero_of_inner_word (hL : IsEnergy c Ω e L) {x : F}
    (hx : ∀ l, inner ℂ (IsFockRep.word c Ω e l) x = 0) : x = 0 := by
  refine hL.dense.eq_zero_of_inner_right ℂ fun y hy ↦ ?_
  have h₁ : D ≤ (ℂ ∙ x)ᗮ := by
    refine hL.eq_span.le.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨l, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hx l)
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h₁ hy)

omit [CompleteSpace F] in
/-- A vector of `D` has the energy `E` if and only if it is orthogonal to every word of a different
energy. -/
private theorem eq_smul_iff (hL : IsEnergy c Ω e L) (E : ℂ) (v : D) :
    L v = E • v ↔
      ∀ l, (energy l : ℂ) / 2 ≠ E → inner ℂ (IsFockRep.word c Ω e l) (v : F) = 0 := by
  have h₁ (l : List (ℕ × κ)) : inner ℂ (IsFockRep.word c Ω e l) ((L v : F) - E • (v : F)) =
      ((energy l : ℂ) / 2 - E) * inner ℂ (IsFockRep.word c Ω e l) (v : F) := by
    obtain ⟨w, hw, hLw⟩ := hL.word l
    have h₂ := hL.symm w v
    rw [hLw, inner_smul_left, Submodule.coe_inner, Submodule.coe_inner, hw, map_div₀, map_natCast,
      map_ofNat] at h₂
    rw [inner_sub_right, inner_smul_right, ← h₂, sub_mul]
  refine ⟨fun hv l hl ↦ ?_, fun hv ↦ Subtype.ext <| sub_eq_zero.mp <|
    hL.eq_zero_of_inner_word fun l ↦ ?_⟩
  · have h₂ := h₁ l
    rw [hv, Submodule.coe_smul, sub_self, inner_zero_right] at h₂
    exact (mul_eq_zero.mp h₂.symm).resolve_left (sub_ne_zero.mpr hl)
  · rw [Submodule.coe_smul, h₁]
    by_cases hl : (energy l : ℂ) / 2 = E
    · rw [hl, sub_self, zero_mul]
    · rw [hv l hl, mul_zero]

omit [CompleteSpace F] in
/-- Words of different energies are orthogonal. -/
private theorem inner_word_word (hL : IsEnergy c Ω e L) {l l' : List (ℕ × κ)}
    (hl : energy l ≠ energy l') :
    inner ℂ (IsFockRep.word c Ω e l) (IsFockRep.word c Ω e l') = 0 := by
  obtain ⟨w, hw, hLw⟩ := hL.word l'
  rw [← hw]
  refine (hL.eq_smul_iff _ w).mp hLw l fun h₁ ↦ hl ?_
  exact_mod_cast (div_left_inj₀ (two_ne_zero (α := ℂ))).mp h₁

omit [CompleteSpace F] in
/-- If a finite orthonormal family of words contains all words of the energy `M / 2`, then the
eigenvectors for this energy are the linear combinations of the family. -/
private theorem eq_smul_iff_exists (hL : IsEnergy c Ω e L) {S : Type*} [Fintype S] {M : ℕ}
    {l : S → List (ℕ × κ)} (hl : Orthonormal ℂ fun s ↦ IsFockRep.word c Ω e (l s))
    (hM : ∀ s, energy (l s) = M) (hu : ∀ l', energy l' = M → ∃ s, l' = l s) (v : D) :
    L v = ((M : ℂ) / 2) • v ↔
      ∃ z : S → ℂ, (v : F) = ∑ s, z s • IsFockRep.word c Ω e (l s) := by
  rw [hL.eq_smul_iff]
  refine ⟨fun hv ↦ ⟨fun s ↦ inner ℂ (IsFockRep.word c Ω e (l s)) (v : F), sub_eq_zero.mp <|
    hL.eq_zero_of_inner_word fun l' ↦ ?_⟩, ?_⟩
  · rw [inner_sub_right]
    by_cases hl' : energy l' = M
    · obtain ⟨s, rfl⟩ := hu l' hl'
      rw [hl.inner_right_fintype, sub_self]
    · rw [hv l' fun h₁ ↦ hl' ?_, inner_sum, Finset.sum_eq_zero, sub_zero]
      · intro s _
        rw [inner_smul_right, hL.inner_word_word (by rwa [hM]), mul_zero]
      · exact_mod_cast (div_left_inj₀ (two_ne_zero (α := ℂ))).mp h₁
  · rintro ⟨z, hz⟩ l' hl'
    rw [hz, inner_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [inner_smul_right, hL.inner_word_word fun h₁ ↦ hl' (by rw [h₁, hM]), mul_zero]

end IsEnergy

omit [CompleteSpace F] in
/-- The rotations multiply every word by the phase of its energy. -/
private theorem rotation_word {θ : ℝ} {r : h →L[ℂ] h} {W : F →L[ℂ] F}
    (hr : ∀ (n : ℕ) (i : κ), r (e (n, i)) = Complex.exp ((n + 1 / 2) * θ * Complex.I) • e (n, i))
    (hWΩ : W Ω = Ω) (hW : ∀ f, W * c f = c (r f) * W) (l : List (ℕ × κ)) :
    W (word c Ω e l) = Complex.exp ((energy l : ℂ) / 2 * θ * Complex.I) • word c Ω e l := by
  induction l with
  | nil => simp [word_nil, hWΩ, energy]
  | cons p l ih =>
    obtain ⟨n, i⟩ := p
    have h₁ := map_fieldCreation (c₂ := c) (u := r.toLinearMap) (V := W)
      (fun f x ↦ DFunLike.congr_fun (hW f) x) (e (n, i)) (word c Ω e l)
    rw [word_cons, h₁, ih, ContinuousLinearMap.coe_coe, hr, fieldCreation_smul,
      smul_apply, map_smul, smul_smul, ← Complex.exp_add, energy]
    congr 2
    push_cast
    ring

omit [CompleteSpace F] in
private theorem inner_word_rotation (hL : IsEnergy c Ω e L) {θ : ℝ} {r : h →L[ℂ] h} {W : F →L[ℂ] F}
    (hr : ∀ (n : ℕ) (i : κ), r (e (n, i)) = Complex.exp ((n + 1 / 2) * θ * Complex.I) • e (n, i))
    (hWΩ : W Ω = Ω) (hW : ∀ f, W * c f = c (r f) * W) (l : List (ℕ × κ)) (v : F) :
    inner ℂ (word c Ω e l) (W v) =
      Complex.exp ((energy l : ℂ) / 2 * θ * Complex.I) * inner ℂ (word c Ω e l) v := by
  have h₁ : (innerSL ℂ (word c Ω e l)).comp W =
      Complex.exp ((energy l : ℂ) / 2 * θ * Complex.I) • innerSL ℂ (word c Ω e l) := by
    refine ContinuousLinearMap.ext_on (hL.eq_span ▸ hL.dense) ?_
    rintro _ ⟨l', rfl⟩
    change inner ℂ (word c Ω e l) (W (word c Ω e l')) = _ * inner ℂ (word c Ω e l) (word c Ω e l')
    rw [rotation_word hr hWΩ hW, inner_smul_right]
    by_cases hl : energy l = energy l'
    · rw [hl]
    · rw [hL.inner_word_word hl, mul_zero, mul_zero]
  exact DFunLike.congr_fun h₁ v

/-- A complex number is determined by its phases. -/
private theorem eq_of_forall_exp_eq {z E : ℂ}
    (h : ∀ θ : ℝ, Complex.exp (z * θ * Complex.I) = Complex.exp (E * θ * Complex.I)) : z = E := by
  by_contra hz
  have hz' : z - E ≠ 0 := sub_ne_zero.mpr hz
  have h₁ : Complex.exp ((z - E) * (‖z - E‖⁻¹ : ℝ) * Complex.I) = 1 := by
    rw [sub_mul, sub_mul, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h₁
  have h₂ := congrArg norm hn
  rw [norm_mul, norm_mul, Complex.norm_real, norm_inv, norm_norm,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz')] at h₂
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, mul_one, Complex.norm_intCast,
    Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h₂
  obtain rfl | hn₀ := eq_or_ne n 0
  · simp at h₂
  · have h₃ : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn₀
    nlinarith [Real.pi_gt_three]

omit [CompleteSpace F] in
/-- The rotations multiply a vector by the phases of `E` if and only if it is orthogonal to every
word of a different energy. -/
private theorem forall_rotation_iff (hL : IsEnergy c Ω e L) {r : ℝ → h →L[ℂ] h} {W : ℝ → F →L[ℂ] F}
    (hr : ∀ (θ : ℝ) (n : ℕ) (i : κ),
      r θ (e (n, i)) = Complex.exp ((n + 1 / 2) * θ * Complex.I) • e (n, i))
    (hWΩ : ∀ θ, W θ Ω = Ω) (hW : ∀ θ f, W θ * c f = c (r θ f) * W θ) (E : ℂ) (v : F) :
    (∀ l, (energy l : ℂ) / 2 ≠ E → inner ℂ (word c Ω e l) v = 0) ↔
      ∀ θ : ℝ, W θ v = Complex.exp (E * θ * Complex.I) • v := by
  have h₂ (θ : ℝ) (l : List (ℕ × κ)) :
      inner ℂ (word c Ω e l) (W θ v - Complex.exp (E * θ * Complex.I) • v) =
        (Complex.exp ((energy l : ℂ) / 2 * θ * Complex.I) - Complex.exp (E * θ * Complex.I)) *
          inner ℂ (word c Ω e l) v := by
    rw [inner_sub_right, inner_smul_right, inner_word_rotation hL (hr θ) (hWΩ θ) (hW θ), sub_mul]
  refine ⟨fun hv θ ↦ sub_eq_zero.mp <| hL.eq_zero_of_inner_word fun l ↦ ?_, fun hv l hl ↦ ?_⟩
  · rw [h₂]
    by_cases hl : (energy l : ℂ) / 2 = E
    · rw [hl, sub_self, zero_mul]
    · rw [hv l hl, mul_zero]
  · by_contra h₃
    refine hl (eq_of_forall_exp_eq fun θ ↦ ?_)
    have h₄ := h₂ θ l
    rw [hv θ, sub_self, inner_zero_right] at h₄
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₄.symm).resolve_right h₃)

omit [CompleteSpace F] in
/-- The parity operator multiplies a word by the parity of its energy. -/
private theorem parity_word {P : F →L[ℂ] F} (hP : P Ω = Ω)
    (hPc : ∀ f, P * c f = -(c f * P)) (l : List (ℕ × κ)) :
    P (word c Ω e l) = (-1 : ℂ) ^ energy l • word c Ω e l := by
  induction l with
  | nil => simp [word_nil, hP, energy]
  | cons p l ih =>
    have h₁ := map_fieldCreation (c₂ := c) (u := -LinearMap.id) (V := P)
      (fun f x ↦ by simpa using DFunLike.congr_fun (hPc f) x) (e p) (word c Ω e l)
    rw [word_cons, h₁, ih, energy, pow_add, pow_succ, pow_mul]
    simp

/-- An eigenvector of `L` has an energy `n / 2`, and the parity operator multiplies it by
`(-1) ^ n`. -/
private theorem exists_parity_eq (hL : IsEnergy c Ω e L) {P : F →L[ℂ] F} (hPs : IsSelfAdjoint P)
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {v : D} (hv : v ≠ 0) {E : ℂ}
    (hE : L v = E • v) : ∃ n : ℕ, (n : ℂ) / 2 = E ∧ P v = (-1 : ℂ) ^ n • (v : F) := by
  have hO := (hL.eq_smul_iff E v).mp hE
  obtain ⟨l₁, hl₁⟩ : ∃ l, inner ℂ (word c Ω e l) (v : F) ≠ 0 := by
    by_contra! h₁
    exact hv (Subtype.ext (hL.eq_zero_of_inner_word h₁))
  have hl₁E : (energy l₁ : ℂ) / 2 = E := by
    by_contra h₁
    exact hl₁ (hO l₁ h₁)
  refine ⟨energy l₁, hl₁E, sub_eq_zero.mp <| hL.eq_zero_of_inner_word fun l ↦ ?_⟩
  have h₂ : inner ℂ (word c Ω e l) (P v) =
      (-1 : ℂ) ^ energy l * inner ℂ (word c Ω e l) (v : F) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hPs.adjoint_eq, parity_word hP hPc,
      inner_smul_left]
    simp
  rw [inner_sub_right, inner_smul_right, h₂]
  by_cases hl : energy l = energy l₁
  · rw [hl, sub_self]
  · rw [hO l fun h₃ ↦ hl ?_, mul_zero, mul_zero, sub_zero]
    exact_mod_cast (div_left_inj₀ (two_ne_zero (α := ℂ))).mp (h₃.trans hl₁E.symm)

/-- An eigenvector of `L` lies in the even part if and only if its energy is a natural number, and
it is orthogonal to the even part if and only if its energy is a natural number plus `1 / 2`. -/
private theorem mem_even_iff (hc : IsFockRep c Ω) (hL : IsEnergy c Ω e L) {j : H →ₗᵢ[ℂ] F}
    (hj : IsEvenPart c Ω j) {v : D} (hv : v ≠ 0) {E : ℂ} (hE : L v = E • v) :
    ((v : F) ∈ Set.range j ↔ ∃ n : ℕ, E = n) ∧
      ((v : F) ∈ (LinearMap.range j.toLinearMap)ᗮ ↔ ∃ n : ℕ, E = n + 1 / 2) := by
  obtain ⟨P, hPs, -, hP, hPc⟩ := hc.exists_parity
  obtain ⟨n, rfl, hn⟩ := exists_parity_eq hL hPs hP hPc hv hE
  have hv' : (v : F) ≠ 0 := fun h₁ ↦ hv (Subtype.ext h₁)
  have hne : -(v : F) ≠ v := fun h₁ ↦ hv' <| by
    simpa [← two_smul ℂ] using eq_neg_iff_add_eq_zero.mp h₁.symm
  obtain ⟨h₁, h₂⟩ := hc.mem_range_iff hj hP hPc (v : F)
  rw [h₁, h₂, hn]
  obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := n.even_or_odd
  · rw [Even.neg_one_pow ⟨q, rfl⟩, one_smul]
    refine ⟨iff_of_true rfl ⟨q, by push_cast; ring⟩, iff_of_false hne.symm ?_⟩
    rintro ⟨m, hm⟩
    have h₃ : ((q + q : ℕ) : ℂ) = (2 * m + 1 : ℕ) := by
      push_cast at hm ⊢
      linear_combination 2 * hm
    have h₄ : q + q = 2 * m + 1 := by exact_mod_cast h₃
    omega
  · rw [Odd.neg_one_pow ⟨q, rfl⟩, neg_one_smul]
    refine ⟨iff_of_false hne ?_, iff_of_true rfl ⟨q, by push_cast; ring⟩⟩
    rintro ⟨m, hm⟩
    have h₃ : ((2 * q + 1 : ℕ) : ℂ) = (2 * m : ℕ) := by
      push_cast at hm ⊢
      linear_combination 2 * hm
    have h₄ : 2 * q + 1 = 2 * m := by exact_mod_cast h₃
    omega

/-- A vector that is orthogonal to all words of energy different from `E` has finite energy, because
the modes of high energy map it to zero. -/
private theorem mem_of_inner_word (hc : IsFockRep c Ω) (hL : IsEnergy c Ω e L) {E : ℂ} {v : F}
    (hv : ∀ l, (energy l : ℂ) / 2 ≠ E → inner ℂ (word c Ω e l) v = 0) :
    v ∈ ⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) := by
  refine (Submodule.mem_iInf _).mpr fun i ↦ ⟨⌈‖E‖⌉₊, fun k hk ↦ ?_⟩
  lift k to ℕ using (Int.natCast_nonneg _).trans hk
  have hk' : ‖E‖ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  refine hL.eq_zero_of_inner_word fun l ↦ ?_
  rw [fieldMode_natCast, ← hc.inner_fieldCreation_left, ← word_cons]
  refine hv _ fun hE ↦ ?_
  rw [← hE, norm_div, Complex.norm_natCast, RCLike.norm_ofNat, energy] at hk'
  push_cast at hk'
  linarith [(Nat.cast_nonneg (energy l) : (0 : ℝ) ≤ _)]

end words

/-! ### The sum of the operators `L 0` on words -/

section sum

variable {e : HilbertBasis (ℕ × ι) ℂ h}
  {ψ : ι → ℤ → Module.End ℂ (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)}

/-- A word lies in the subspace and is an eigenvector of `∑ i, L 0`. -/
private theorem sum_virasoro_word (hc : IsFockRep c Ω) (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v) (l : List (ℕ × ι)) :
    ∃ w : (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F),
      (w : F) = word c Ω e l ∧ (∑ i, (hψ i).virasoro 0) w = ((energy l : ℂ) / 2) • w := by
  induction l with
  | nil =>
    obtain ⟨-, hΩ, -⟩ := hc.exists_isFermionModes_iInf e
    exact ⟨⟨Ω, hΩ⟩, (word_nil _).symm, by
      rw [hc.sum_virasoro_vacuum hψ hψc hΩ 0 (by omega)]
      simp [energy]⟩
  | cons p l ih =>
    obtain ⟨n, i⟩ := p
    obtain ⟨w, hw, hL⟩ := ih
    refine ⟨ψ i (Int.negSucc n) w, by rw [hψc, hw, word_cons, fieldMode_negSucc], ?_⟩
    rw [hc.sum_virasoro_mode_apply hψ hψc, hL, map_smul, add_zero, ← sub_smul, energy,
      Int.cast_negSucc]
    congr 1
    push_cast
    ring

private theorem isEnergy_sum (hc : IsFockRep c Ω) (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v) :
    IsEnergy c Ω e (∑ i, (hψ i).virasoro 0) where
  dense := (hc.dense_iInf_and_eq_span e).1
  eq_span := (hc.dense_iInf_and_eq_span e).2
  symm v w := by
    simp only [LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (hψ i).inner_virasoro_left (hc.inner_mode_iInf_left hψc i) 0 v w
  word := hc.sum_virasoro_word hψ hψc

end sum

/-! ### The theorems -/

/-- **The Virasoro algebra on the Fock space of finitely many real free fermions.** The modes
`ψ i k` of the fermions `i : ι` along a Hilbert basis `e (n, i)` of the one-particle space act on
the dense subspace of the vectors of finite energy. The sums `∑ i, L n` of their operators satisfy
the Virasoro relations with the central element `N / 2`, where `N` is the number of the fermions.
The operator with the index `n` is adjoint to that with the index `-n`. The vacuum lies in the
subspace and is mapped to zero for `n ≥ -1`. The subspace is spanned by eigenvectors of the operator
with the index `0` with eigenvalues in `0, 1 / 2, 1, …`.
`module: multiplet-fock-virasoro.main` -/
theorem exists_virasoro_sum (hc : IsFockRep c Ω) (e : HilbertBasis (ℕ × ι) ℂ h) :
    let D := ⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i))
    ∃ (ψ : ι → ℤ → Module.End ℂ D) (hψ : ∀ i, IsFermionModes 1 (ψ i)),
      (∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v) ∧
      Dense (D : Set F) ∧
      IsVirasoro ℂ (fun n ↦ ∑ i, (hψ i).virasoro n)
        (((Fintype.card ι : ℂ) / 2) • (1 : Module.End ℂ D)) ∧
      (∀ n v w, inner ℂ ((∑ i, (hψ i).virasoro n) v) w =
        inner ℂ v ((∑ i, (hψ i).virasoro (-n)) w)) ∧
      (∃ hΩ : Ω ∈ D, ∀ n : ℤ, -1 ≤ n → (∑ i, (hψ i).virasoro n) ⟨Ω, hΩ⟩ = 0) ∧
      ⨆ n : ℕ, Module.End.eigenspace (∑ i, (hψ i).virasoro 0) ((n : ℂ) / 2) = ⊤ := by
  intro D
  obtain ⟨⟨ψ, hψ, hψc⟩, hΩ, -⟩ := hc.exists_isFermionModes_iInf e
  have hL := hc.isEnergy_sum hψ hψc
  refine ⟨ψ, hψ, hψc, hL.dense,
    IsFermionModes.isVirasoro_sum hψ (hc.mode_anticomm_of_ne hψc), fun n v w ↦ ?_,
    ⟨hΩ, hc.sum_virasoro_vacuum hψ hψc hΩ⟩, ?_⟩
  · simp only [LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (hψ i).inner_virasoro_left (hc.inner_mode_iInf_left hψc i) n v w
  set S : Submodule ℂ D := ⨆ n : ℕ, Module.End.eigenspace (∑ i, (hψ i).virasoro 0) ((n : ℂ) / 2)
  have h₁ : D ≤ S.map D.subtype := by
    refine hL.eq_span.le.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨l, rfl⟩
    obtain ⟨w, hw, hLw⟩ := hL.word l
    exact ⟨w, Submodule.mem_iSup_of_mem (energy l) (Module.End.mem_eigenspace_iff.mpr hLw), hw⟩
  refine eq_top_iff.mpr fun v _ ↦ ?_
  obtain ⟨w, hw, hwv⟩ := h₁ v.2
  exact Subtype.ext hwv ▸ hw

variable {e : HilbertBasis (ℕ × ι) ℂ h}
  {ψ : ι → ℤ → Module.End ℂ (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)}

/-- **The eigenvectors of the sum of the operators `L 0` are those of the rotations.** Let `W θ` be
the second quantised rotations, for which the vector `e (n, i)` of the Hilbert basis has the energy
`n + 1 / 2`. Every `W θ` multiplies a vector of the Fock space by `exp (i E θ)` if and only if the
vector has finite energy and is an eigenvector of `∑ i, L 0` with the eigenvalue `E`.
`module: multiplet-fock-virasoro.rotation` -/
theorem virasoro_sum_zero_eq_smul_iff (hc : IsFockRep c Ω) (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v)
    {r : ℝ → h →L[ℂ] h} {W : ℝ → F →L[ℂ] F}
    (hr : ∀ (θ : ℝ) (n : ℕ) (i : ι),
      r θ (e (n, i)) = Complex.exp ((n + 1 / 2) * θ * Complex.I) • e (n, i))
    (hWΩ : ∀ θ, W θ Ω = Ω) (hW : ∀ θ f, W θ * c f = c (r θ f) * W θ) (E : ℂ) (v : F) :
    (∃ w : (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F),
      (w : F) = v ∧ (∑ i, (hψ i).virasoro 0) w = E • w) ↔
      ∀ θ : ℝ, W θ v = Complex.exp (E * θ * Complex.I) • v := by
  have hL := hc.isEnergy_sum hψ hψc
  rw [← forall_rotation_iff hL hr hWΩ hW]
  constructor
  · rintro ⟨w, rfl, hw⟩
    exact (hL.eq_smul_iff E w).mp hw
  · exact fun hv ↦ ⟨⟨v, hc.mem_of_inner_word hL hv⟩, rfl, (hL.eq_smul_iff E _).mpr hv⟩

/-- **The lowest energies.** The eigenvectors of `∑ i, L 0` for the eigenvalue `0` are the multiples
of the vacuum, and those for `1 / 2` are the linear combinations of the vectors `c (e (0, i)) Ω`. An
eigenvector lies in the even part if and only if its eigenvalue is a natural number `n`, and it is
orthogonal to the even part if and only if its eigenvalue is `n + 1 / 2`.
`module: multiplet-fock-virasoro.energies` -/
theorem virasoro_sum_zero_eigenvectors (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F}
    (hj : IsEvenPart c Ω j) (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v)
    (v : (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)) :
    ((∑ i, (hψ i).virasoro 0) v = 0 ↔ ∃ z : ℂ, (v : F) = z • Ω) ∧
      ((∑ i, (hψ i).virasoro 0) v = (1 / 2 : ℂ) • v ↔
        ∃ z : ι → ℂ, (v : F) = ∑ i, z i • c (e (0, i)) Ω) ∧
      ∀ E : ℂ, v ≠ 0 → (∑ i, (hψ i).virasoro 0) v = E • v →
        ((v : F) ∈ Set.range j ↔ ∃ n : ℕ, E = n) ∧
        ((v : F) ∈ (LinearMap.range j.toLinearMap)ᗮ ↔ ∃ n : ℕ, E = n + 1 / 2) := by
  classical
  have hL := hc.isEnergy_sum hψ hψc
  have hw (i : ι) : word c Ω e [(0, i)] = c (e (0, i)) Ω := by
    rw [word_cons, word_nil, hc.fieldCreation_vacuum]
  refine ⟨?_, ?_, fun E hv hE ↦ hc.mem_even_iff hL hj hv hE⟩
  · have h₁ := hL.eq_smul_iff_exists (S := Unit) (M := 0) (l := fun _ ↦ [])
      ⟨fun _ ↦ by rw [word_nil, hc.norm_vacuum], fun _ _ h₁ ↦ (h₁ rfl).elim⟩ (fun _ ↦ rfl)
      (fun l hl ↦ ⟨(), energy_eq_zero hl⟩) v
    rw [Nat.cast_zero, zero_div, zero_smul] at h₁
    rw [h₁]
    simp only [word_nil, Finset.univ_unique, Finset.sum_singleton]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z (), hz⟩, fun ⟨z, hz⟩ ↦ ⟨fun _ ↦ z, hz⟩⟩
  · have h₂ : Orthonormal ℂ fun i ↦ word c Ω e [(0, i)] := by
      rw [orthonormal_iff_ite]
      intro i i'
      rw [hw, hw, hc.inner_apply, orthonormal_iff_ite.mp e.orthonormal]
      simp
    have h₁ := hL.eq_smul_iff_exists (M := 1) h₂ (fun _ ↦ rfl) (fun l hl ↦ energy_eq_one hl) v
    simpa only [hw, Nat.cast_one] using h₁

omit [CompleteSpace F] in
/-- If the derivative of `t ↦ W t w` at `0` is `i T w` for the vectors `w` of a spanning family,
then it is so for all vectors. -/
private theorem hasDerivAt_of_mem_span {β : Type*} {f : β → F} {D : Submodule ℂ F}
    (hD : D = Submodule.span ℂ (Set.range f)) {T : Module.End ℂ D} {W : ℝ → F →L[ℂ] F}
    (hf : ∀ l, ∃ w : D, f l = w ∧ HasDerivAt (fun t ↦ W t w) (Complex.I • (T w : F)) 0) (v : D) :
    HasDerivAt (fun t ↦ W t v) (Complex.I • (T v : F)) 0 := by
  let S : Submodule ℂ D :=
    { carrier := {v | HasDerivAt (fun t ↦ W t v) (Complex.I • (T v : F)) 0}
      zero_mem' := by simpa using hasDerivAt_const (0 : ℝ) (0 : F)
      add_mem' := fun {v w} hv hw ↦ by
        simpa [Pi.add_def] using HasDerivAt.add hv hw
      smul_mem' := fun a v hv ↦ by
        simpa [Pi.smul_def, smul_comm a Complex.I] using HasDerivAt.const_smul a hv }
  have h₁ : D ≤ S.map D.subtype := by
    refine hD.le.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨l, rfl⟩
    obtain ⟨w, hw, h₂⟩ := hf l
    exact ⟨w, h₂, hw.symm⟩
  obtain ⟨w, hw, hwv⟩ := h₁ v.2
  exact Subtype.ext hwv ▸ hw

/-- Let `R t` be operators on the one-particle space with `R 0 = 1`, and `W t` operators on the Fock
space that fix the vacuum and intertwine the field with `R t`. If the derivative of
`t ↦ R t (e (n, i))` at `0` is
`i (x (n + 1 / 2) e (n, i) + y n e (n - 1, i) + z (n + 1) e (n + 1, i))` for every `n` and `i`, then
the derivative of `t ↦ W t v` at `0` is `i ∑ i, (x L 0 + y L 1 + z L (-1)) v` for every `v` of
finite energy. `module: multiplet-fock-virasoro.derivative` -/
theorem hasDerivAt_sum_of_intertwine (hc : IsFockRep c Ω) (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v)
    {R : ℝ → h →L[ℂ] h} {W : ℝ → F →L[ℂ] F}
    (hR : R 0 = 1) (hWΩ : ∀ t, W t Ω = Ω) (hW : ∀ t f, W t * c f = c (R t f) * W t) {x y z : ℂ}
    (hd : ∀ (n : ℕ) (i : ι), HasDerivAt (fun t ↦ R t (e (n, i)))
      (Complex.I • ((x * (n + 1 / 2)) • e (n, i) + (y * n) • e (n - 1, i) +
        (z * (n + 1)) • e (n + 1, i))) 0)
    (v : (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)) :
    HasDerivAt (fun t ↦ W t v) (Complex.I • ((x • (∑ i, (hψ i).virasoro 0) v +
      y • (∑ i, (hψ i).virasoro 1) v + z • (∑ i, (hψ i).virasoro (-1)) v :
        (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)) : F)) 0 := by
  obtain ⟨-, hΩ, -⟩ := hc.exists_isFermionModes_iInf e
  have hword := hc.exists_word_hasDerivAt (L := fun m ↦ ∑ i, (hψ i).virasoro m) hψc
    (hc.sum_virasoro_mode_apply hψ hψc) hΩ (hc.sum_virasoro_vacuum hψ hψc hΩ) hR hWΩ hW hd
  have hD := (hc.dense_iInf_and_eq_span e).2
  exact hasDerivAt_of_mem_span hD (T := x • (∑ i, (hψ i).virasoro 0) +
    y • (∑ i, (hψ i).virasoro 1) + z • (∑ i, (hψ i).virasoro (-1)))
    (fun l ↦ (hword l).imp fun w hw ↦ ⟨hw.1, hw.2.2⟩) v

end CftAnyons.IsFockRep
