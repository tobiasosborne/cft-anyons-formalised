/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermionModes
public import CftAnyons.Defs.FockModes
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.Virasoro
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import CftAnyons.Results.Fermion.FermionVirasoro
import CftAnyons.Results.Fermion.FockModes
import CftAnyons.Results.Fermion.FockRepresentationRules
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The Virasoro algebra on the Fock space of the real free fermion

On the vectors of finite energy in the Fock space the quadratic operators of the half-integer modes
satisfy the Virasoro relations with the central element `1 / 2`. The eigenvectors of `L 0` are the
common eigenvectors of the second quantised rotations, for which the vector `e n` of the Hilbert
basis has the energy `n + 1 / 2`. The lowest eigenvalue is `0` on the even part, with the vacuum as
the only eigenvector up to a factor, and `1 / 2` on the orthogonal complement of the even part.

This is a representation of the Virasoro algebra on the Fock space. It is not a statement on the
central charge of the net of the even part.
-/

@[expose] public section

namespace CftAnyons.IsFockRep

attribute [local instance] LieRing.ofAssociativeRing

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-! ### Words and their energies

Every statement on the eigenvectors of `L 0` goes through the words in the creation operators along
the Hilbert basis: a vector has the energy `E` if and only if it is orthogonal to every word of a
different energy. -/

/-- The word `a*(e n₁) ⋯ a*(e nₘ) Ω`. -/
private noncomputable def word (c : h →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (e : ℕ → h) (l : List ℕ) : F :=
  (l.map fun n ↦ fieldCreation c (e n)).prod Ω

/-- Twice the energy of a word. -/
private def energy : List ℕ → ℕ
  | [] => 0
  | n :: l => 2 * n + 1 + energy l

omit [CompleteSpace F] in
private theorem word_nil (e : ℕ → h) : word c Ω e [] = Ω := by simp [word]

omit [CompleteSpace F] in
private theorem word_cons (e : ℕ → h) (n : ℕ) (l : List ℕ) :
    word c Ω e (n :: l) = fieldCreation c (e n) (word c Ω e l) := by simp [word]

private theorem energy_eq_zero {l : List ℕ} (hl : energy l = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons n l => simp [energy] at hl

private theorem energy_eq_one {l : List ℕ} (hl : energy l = 1) : l = [0] := by
  cases l with
  | nil => simp [energy] at hl
  | cons n l =>
    simp only [energy] at hl
    rw [energy_eq_zero (l := l) (by omega), show n = 0 by omega]

/-- A vector that is orthogonal to all words is zero. -/
private theorem eq_zero_of_inner_word (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) {x : F}
    (hx : ∀ l, inner ℂ (word c Ω e l) x = 0) : x = 0 := by
  refine (hc.dense_finiteModeSpace e).eq_zero_of_inner_right ℂ fun y hy ↦ ?_
  rw [hc.finiteModeSpace_eq_span e] at hy
  have h₁ : Submodule.span ℂ (Set.range (word c Ω e)) ≤ (ℂ ∙ x)ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hx l)
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (h₁ hy)

/-- A vector that is orthogonal to all words of energy different from `E` is mapped to zero by the
modes of high energy. -/
private theorem mem_of_inner_word (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) {E : ℂ} {v : F}
    (hv : ∀ l, (energy l : ℂ) / 2 ≠ E → inner ℂ (word c Ω e l) v = 0) :
    v ∈ finiteModeSpace (fieldMode c e) := by
  refine ⟨⌈‖E‖⌉₊, fun k hk ↦ ?_⟩
  lift k to ℕ using (Int.natCast_nonneg _).trans hk
  have hk' : ‖E‖ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  refine hc.eq_zero_of_inner_word e fun l ↦ ?_
  rw [fieldMode_natCast, ← hc.inner_fieldCreation_left, ← word_cons]
  refine hv _ fun hE ↦ ?_
  rw [← hE, norm_div, Complex.norm_natCast, RCLike.norm_ofNat, energy] at hk'
  push_cast at hk'
  linarith [(Nat.cast_nonneg (energy l) : (0 : ℝ) ≤ _)]

/-! ### The operator `L 0` on words -/

section modes

variable {e : HilbertBasis ℕ ℂ h} {ψ : ℤ → Module.End ℂ (finiteModeSpace (fieldMode c e))}

private theorem inner_mode_left (hc : IsFockRep c Ω)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) (k : ℤ)
    (v w : finiteModeSpace (fieldMode c e)) :
    inner ℂ (ψ k v) w = inner ℂ v (ψ (-k - 1) w) := by
  obtain ⟨ψ', -, h₁, h₂, -⟩ := hc.exists_isFermionModes e.orthonormal
  have h₃ : ψ = ψ' := funext fun k ↦ LinearMap.ext fun v ↦ Subtype.ext <| by rw [hψc, h₁]
  exact h₃ ▸ h₂ k v w

private theorem virasoro_vacuum_eq_zero (hc : IsFockRep c Ω) (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) (hΩ : Ω ∈ finiteModeSpace (fieldMode c e))
    (n : ℤ) (hn : -1 ≤ n) : hψ.virasoro n ⟨Ω, hΩ⟩ = 0 := by
  obtain ⟨-, -, -, -, -, h₀⟩ := hc.exists_isFermionModes e.orthonormal
  obtain ⟨h₁, h₂, h₃⟩ := hψ.virasoro_vacuum (Ω := ⟨Ω, hΩ⟩) fun k hk ↦
    Subtype.ext <| (hψc k _).trans (h₀ k (by omega))
  obtain rfl | rfl | hn : n = -1 ∨ n = 0 ∨ 1 ≤ n := by omega
  · exact h₃ odd_one
  · simpa using h₂
  · exact h₁ n hn

/-- A word lies in the subspace and is an eigenvector of `L 0`. -/
private theorem virasoro_word (hc : IsFockRep c Ω) (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) (l : List ℕ) :
    ∃ w : finiteModeSpace (fieldMode c e), (w : F) = word c Ω e l ∧
      hψ.virasoro 0 w = ((energy l : ℂ) / 2) • w := by
  induction l with
  | nil =>
    obtain ⟨-, -, -, -, hΩ, -⟩ := hc.exists_isFermionModes e.orthonormal
    exact ⟨⟨Ω, hΩ⟩, (word_nil _).symm, by
      simp [energy, hc.virasoro_vacuum_eq_zero hψ hψc hΩ 0 (by omega)]⟩
  | cons n l ih =>
    obtain ⟨w, hw, hL⟩ := ih
    refine ⟨ψ (Int.negSucc n) w, by rw [hψc, hw, word_cons, fieldMode_negSucc], ?_⟩
    have h₁ := LinearMap.congr_fun (hψ.lie_virasoro_mode 0 (Int.negSucc n)) w
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hL,
      map_smul, sub_eq_iff_eq_add, add_zero, LinearMap.smul_apply, ← add_smul] at h₁
    rw [h₁, energy, Int.cast_negSucc]
    congr 1
    push_cast
    ring

private theorem inner_word_virasoro (hc : IsFockRep c Ω) (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) (l : List ℕ)
    (v : finiteModeSpace (fieldMode c e)) :
    inner ℂ (word c Ω e l) (hψ.virasoro 0 v : F) =
      (energy l : ℂ) / 2 * inner ℂ (word c Ω e l) (v : F) := by
  obtain ⟨w, hw, hL⟩ := hc.virasoro_word hψ hψc l
  have h₁ := hψ.inner_virasoro_left (hc.inner_mode_left hψc) 0 w v
  rw [hL, inner_smul_left, neg_zero, Submodule.coe_inner, Submodule.coe_inner, hw] at h₁
  rw [← h₁, map_div₀, map_natCast, map_ofNat]

/-- A vector of the subspace has the energy `E` if and only if it is orthogonal to every word of a
different energy. -/
private theorem virasoro_eq_smul_iff (hc : IsFockRep c Ω) (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) (E : ℂ)
    (v : finiteModeSpace (fieldMode c e)) :
    hψ.virasoro 0 v = E • v ↔
      ∀ l, (energy l : ℂ) / 2 ≠ E → inner ℂ (word c Ω e l) (v : F) = 0 := by
  have h₁ (l : List ℕ) : inner ℂ (word c Ω e l) ((hψ.virasoro 0 v : F) - E • (v : F)) =
      ((energy l : ℂ) / 2 - E) * inner ℂ (word c Ω e l) (v : F) := by
    rw [inner_sub_right, inner_smul_right, hc.inner_word_virasoro hψ hψc, sub_mul]
  refine ⟨fun hv l hl ↦ ?_, fun hv ↦ Subtype.ext <| sub_eq_zero.mp <|
    hc.eq_zero_of_inner_word e fun l ↦ ?_⟩
  · have h₂ := h₁ l
    rw [hv, Submodule.coe_smul, sub_self, inner_zero_right] at h₂
    exact (mul_eq_zero.mp h₂.symm).resolve_left (sub_ne_zero.mpr hl)
  · rw [Submodule.coe_smul, h₁]
    by_cases hl : (energy l : ℂ) / 2 = E
    · rw [hl, sub_self, zero_mul]
    · rw [hv l hl, mul_zero]

/-- Words of different energies are orthogonal. -/
private theorem inner_word_word (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) {l l' : List ℕ}
    (hl : energy l ≠ energy l') : inner ℂ (word c Ω e l) (word c Ω e l') = 0 := by
  obtain ⟨ψ, hψ, hψc, -⟩ := hc.exists_isFermionModes e.orthonormal
  obtain ⟨w, hw, hL⟩ := hc.virasoro_word hψ hψc l'
  rw [← hw]
  refine (hc.virasoro_eq_smul_iff hψ hψc _ w).mp hL l fun h₁ ↦ hl ?_
  exact_mod_cast (div_left_inj₀ (two_ne_zero (α := ℂ))).mp h₁

end modes

/-- **The Virasoro algebra on the Fock space of the real free fermion.** The modes `ψ k` of a Fock
representation along a Hilbert basis `e` of the one-particle space act on the dense subspace of the
vectors of finite energy, and their operators `L n` satisfy the Virasoro relations with the central
element `1 / 2`. `L n` is adjoint to `L (-n)`. The vacuum lies in the subspace, and `L n` maps it to
zero for `n ≥ -1`. The subspace is spanned by eigenvectors of `L 0` with eigenvalues in
`0, 1 / 2, 1, …`.
`module: fock-virasoro.main` -/
theorem exists_virasoro (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) :
    let D := finiteModeSpace (fieldMode c e)
    ∃ (ψ : ℤ → Module.End ℂ D) (hψ : IsFermionModes 1 ψ),
      (∀ k v, (ψ k v : F) = fieldMode c e k v) ∧
      Dense (D : Set F) ∧
      IsVirasoro ℂ hψ.virasoro ((2 : ℂ)⁻¹ • (1 : Module.End ℂ D)) ∧
      (∀ n v w, inner ℂ (hψ.virasoro n v) w = inner ℂ v (hψ.virasoro (-n) w)) ∧
      (∃ hΩ : Ω ∈ D, ∀ n : ℤ, -1 ≤ n → hψ.virasoro n ⟨Ω, hΩ⟩ = 0) ∧
      ⨆ n : ℕ, Module.End.eigenspace (hψ.virasoro 0) ((n : ℂ) / 2) = ⊤ := by
  intro D
  obtain ⟨ψ, hψ, hψc, hadj, hΩ, -⟩ := hc.exists_isFermionModes e.orthonormal
  refine ⟨ψ, hψ, hψc, hc.dense_finiteModeSpace e, hψ.isVirasoro, hψ.inner_virasoro_left hadj,
    ⟨hΩ, hc.virasoro_vacuum_eq_zero hψ hψc hΩ⟩, ?_⟩
  set S : Submodule ℂ D := ⨆ n : ℕ, Module.End.eigenspace (hψ.virasoro 0) ((n : ℂ) / 2)
  have h₁ : D ≤ S.map D.subtype := by
    refine (hc.finiteModeSpace_eq_span e).le.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨l, rfl⟩
    obtain ⟨w, hw, hL⟩ := hc.virasoro_word hψ hψc l
    exact ⟨w, Submodule.mem_iSup_of_mem (energy l) (Module.End.mem_eigenspace_iff.mpr hL), hw⟩
  refine eq_top_iff.mpr fun v _ ↦ ?_
  obtain ⟨w, hw, hwv⟩ := h₁ v.2
  exact Subtype.ext hwv ▸ hw

variable {e : HilbertBasis ℕ ℂ h} {ψ : ℤ → Module.End ℂ (finiteModeSpace (fieldMode c e))}

omit [CompleteSpace F] in
/-- The rotations multiply every word by the phase of its energy. -/
private theorem rotation_word {e : ℕ → h} {θ : ℝ} {r : h →L[ℂ] h} {W : F →L[ℂ] F}
    (hr : ∀ n : ℕ, r (e n) = Complex.exp ((n + 1 / 2) * θ * Complex.I) • e n)
    (hWΩ : W Ω = Ω) (hW : ∀ f, W * c f = c (r f) * W) (l : List ℕ) :
    W (word c Ω e l) = Complex.exp ((energy l : ℂ) / 2 * θ * Complex.I) • word c Ω e l := by
  induction l with
  | nil => simp [word_nil, hWΩ, energy]
  | cons n l ih =>
    have h₁ := map_fieldCreation (c₂ := c) (u := r.toLinearMap) (V := W)
      (fun f x ↦ DFunLike.congr_fun (hW f) x) (e n) (word c Ω e l)
    rw [word_cons, h₁, ih, ContinuousLinearMap.coe_coe, hr, fieldCreation_smul,
      smul_apply, map_smul, smul_smul, ← Complex.exp_add, energy]
    congr 2
    push_cast
    ring

private theorem inner_word_rotation (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) {θ : ℝ}
    {r : h →L[ℂ] h} {W : F →L[ℂ] F}
    (hr : ∀ n : ℕ, r (e n) = Complex.exp ((n + 1 / 2) * θ * Complex.I) • e n)
    (hWΩ : W Ω = Ω) (hW : ∀ f, W * c f = c (r f) * W) (l : List ℕ) (v : F) :
    inner ℂ (word c Ω e l) (W v) =
      Complex.exp ((energy l : ℂ) / 2 * θ * Complex.I) * inner ℂ (word c Ω e l) v := by
  have h₁ : (innerSL ℂ (word c Ω e l)).comp W =
      Complex.exp ((energy l : ℂ) / 2 * θ * Complex.I) • innerSL ℂ (word c Ω e l) := by
    refine ContinuousLinearMap.ext_on (hc.finiteModeSpace_eq_span e ▸ hc.dense_finiteModeSpace e) ?_
    rintro _ ⟨l', rfl⟩
    change inner ℂ (word c Ω e l) (W (word c Ω e l')) = _ * inner ℂ (word c Ω e l) (word c Ω e l')
    rw [rotation_word hr hWΩ hW, inner_smul_right]
    by_cases hl : energy l = energy l'
    · rw [hl]
    · rw [hc.inner_word_word e hl, mul_zero, mul_zero]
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

/-- **The eigenvectors of `L 0` are those of the rotations.** Let `W θ` be the second quantised
rotations, for which the vector `e n` of the Hilbert basis has the energy `n + 1 / 2`. Every `W θ`
multiplies a vector of the Fock space by `exp (i E θ)` if and only if the vector has finite energy
and is an eigenvector of `L 0` with the eigenvalue `E`. `module: fock-virasoro.rotation` -/
theorem virasoro_zero_eq_smul_iff (hc : IsFockRep c Ω) (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) {r : ℝ → h →L[ℂ] h} {W : ℝ → F →L[ℂ] F}
    (hr : ∀ (θ : ℝ) (n : ℕ), r θ (e n) = Complex.exp ((n + 1 / 2) * θ * Complex.I) • e n)
    (hWΩ : ∀ θ, W θ Ω = Ω) (hW : ∀ θ f, W θ * c f = c (r θ f) * W θ) (E : ℂ) (v : F) :
    (∃ w : finiteModeSpace (fieldMode c e), (w : F) = v ∧ hψ.virasoro 0 w = E • w) ↔
      ∀ θ : ℝ, W θ v = Complex.exp (E * θ * Complex.I) • v := by
  have h₁ : (∃ w : finiteModeSpace (fieldMode c e), (w : F) = v ∧ hψ.virasoro 0 w = E • w) ↔
      ∀ l, (energy l : ℂ) / 2 ≠ E → inner ℂ (word c Ω e l) v = 0 := by
    constructor
    · rintro ⟨w, rfl, hw⟩
      exact (hc.virasoro_eq_smul_iff hψ hψc E w).mp hw
    · exact fun hv ↦ ⟨⟨v, hc.mem_of_inner_word e hv⟩, rfl,
        (hc.virasoro_eq_smul_iff hψ hψc E _).mpr hv⟩
  have h₂ (θ : ℝ) (l : List ℕ) :
      inner ℂ (word c Ω e l) (W θ v - Complex.exp (E * θ * Complex.I) • v) =
        (Complex.exp ((energy l : ℂ) / 2 * θ * Complex.I) - Complex.exp (E * θ * Complex.I)) *
          inner ℂ (word c Ω e l) v := by
    rw [inner_sub_right, inner_smul_right, hc.inner_word_rotation e (hr θ) (hWΩ θ) (hW θ), sub_mul]
  rw [h₁]
  refine ⟨fun hv θ ↦ sub_eq_zero.mp <| hc.eq_zero_of_inner_word e fun l ↦ ?_, fun hv l hl ↦ ?_⟩
  · rw [h₂]
    by_cases hl : (energy l : ℂ) / 2 = E
    · rw [hl, sub_self, zero_mul]
    · rw [hv l hl, mul_zero]
  · by_contra h₃
    refine hl (eq_of_forall_exp_eq fun θ ↦ ?_)
    have h₄ := h₂ θ l
    rw [hv θ, sub_self, inner_zero_right] at h₄
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₄.symm).resolve_right h₃)

/-- If a word `w` of norm one is the only word of its energy, then the eigenvectors of `L 0` for
this energy are the multiples of `w`. -/
private theorem virasoro_eq_smul_iff_exists (hc : IsFockRep c Ω) (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) {l₀ : List ℕ}
    (hl₀ : ‖word c Ω e l₀‖ = 1) (hu : ∀ l, energy l = energy l₀ → l = l₀)
    (v : finiteModeSpace (fieldMode c e)) :
    hψ.virasoro 0 v = ((energy l₀ : ℂ) / 2) • v ↔ ∃ z : ℂ, (v : F) = z • word c Ω e l₀ := by
  rw [hc.virasoro_eq_smul_iff hψ hψc]
  refine ⟨fun hv ↦ ⟨inner ℂ (word c Ω e l₀) (v : F), sub_eq_zero.mp <|
    hc.eq_zero_of_inner_word e fun l ↦ ?_⟩, ?_⟩
  · rw [inner_sub_right, inner_smul_right]
    by_cases hl : energy l = energy l₀
    · rw [hu l hl, inner_self_eq_norm_sq_to_K, hl₀]
      simp
    · rw [hc.inner_word_word e hl, mul_zero, sub_zero]
      refine hv l fun h₁ ↦ hl ?_
      exact_mod_cast (div_left_inj₀ (two_ne_zero (α := ℂ))).mp h₁
  · rintro ⟨z, hz⟩ l hl
    rw [hz, inner_smul_right, hc.inner_word_word e fun h₁ ↦ hl (by rw [h₁]), mul_zero]

omit [CompleteSpace F] in
/-- The parity operator multiplies a word by the parity of its energy. -/
private theorem parity_word {e : ℕ → h} {P : F →L[ℂ] F} (hP : P Ω = Ω)
    (hPc : ∀ f, P * c f = -(c f * P)) (l : List ℕ) :
    P (word c Ω e l) = (-1 : ℂ) ^ energy l • word c Ω e l := by
  induction l with
  | nil => simp [word_nil, hP, energy]
  | cons n l ih =>
    have h₁ := map_fieldCreation (c₂ := c) (u := -LinearMap.id) (V := P)
      (fun f x ↦ by simpa using DFunLike.congr_fun (hPc f) x) (e n) (word c Ω e l)
    rw [word_cons, h₁, ih, energy, pow_add, pow_succ, pow_mul]
    simp

/-- An eigenvector of `L 0` has an energy `n / 2`, and the parity operator multiplies it by
`(-1) ^ n`. -/
private theorem exists_parity_eq (hc : IsFockRep c Ω) (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) {P : F →L[ℂ] F} (hPs : IsSelfAdjoint P)
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {v : finiteModeSpace (fieldMode c e)}
    (hv : v ≠ 0) {E : ℂ} (hE : hψ.virasoro 0 v = E • v) :
    ∃ n : ℕ, (n : ℂ) / 2 = E ∧ P v = (-1 : ℂ) ^ n • (v : F) := by
  have hO := (hc.virasoro_eq_smul_iff hψ hψc E v).mp hE
  obtain ⟨l₁, hl₁⟩ : ∃ l, inner ℂ (word c Ω e l) (v : F) ≠ 0 := by
    by_contra! h₁
    exact hv (Subtype.ext (hc.eq_zero_of_inner_word e h₁))
  have hl₁E : (energy l₁ : ℂ) / 2 = E := by
    by_contra h₁
    exact hl₁ (hO l₁ h₁)
  refine ⟨energy l₁, hl₁E, sub_eq_zero.mp <| hc.eq_zero_of_inner_word e fun l ↦ ?_⟩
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

/-- **The lowest energies.** The eigenvectors of `L 0` for the eigenvalue `0` are the multiples of
the vacuum, and those for `1 / 2` are the multiples of `c (e 0) Ω`. An eigenvector lies in the even
part if and only if its eigenvalue is a natural number `n`, and it is orthogonal to the even part if
and only if its eigenvalue is `n + 1 / 2`. So the lowest energy is `0` on the even part and `1 / 2`
on its orthogonal complement. `module: fock-virasoro.energies` -/
theorem virasoro_zero_eigenvectors (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    (hψ : IsFermionModes 1 ψ) (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v)
    (v : finiteModeSpace (fieldMode c e)) :
    (hψ.virasoro 0 v = 0 ↔ ∃ z : ℂ, (v : F) = z • Ω) ∧
      (hψ.virasoro 0 v = (1 / 2 : ℂ) • v ↔ ∃ z : ℂ, (v : F) = z • c (e 0) Ω) ∧
      ∀ E : ℂ, v ≠ 0 → hψ.virasoro 0 v = E • v →
        ((v : F) ∈ Set.range j ↔ ∃ n : ℕ, E = n) ∧
        ((v : F) ∈ (LinearMap.range j.toLinearMap)ᗮ ↔ ∃ n : ℕ, E = n + 1 / 2) := by
  have hw : word c Ω e [0] = c (e 0) Ω := by rw [word_cons, word_nil, hc.fieldCreation_vacuum]
  refine ⟨?_, ?_, fun E hv hE ↦ ?_⟩
  · simpa [energy, word_nil] using hc.virasoro_eq_smul_iff_exists hψ hψc (l₀ := [])
      (by rw [word_nil, hc.norm_vacuum]) (fun l hl ↦ energy_eq_zero hl) v
  · have h₁ := hc.virasoro_eq_smul_iff_exists hψ hψc (l₀ := [0])
      (by rw [hw, norm_field_apply hc.isSelfAdjoint hc.mul_self, hc.norm_vacuum,
        e.orthonormal.norm_eq_one, one_mul]) (fun l hl ↦ energy_eq_one hl) v
    simpa [energy, hw] using h₁
  obtain ⟨P, hPs, -, hP, hPc⟩ := hc.exists_parity
  obtain ⟨n, rfl, hn⟩ := hc.exists_parity_eq hψ hψc hPs hP hPc hv hE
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

end CftAnyons.IsFockRep
