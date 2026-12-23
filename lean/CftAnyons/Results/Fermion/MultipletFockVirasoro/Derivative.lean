/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockModes
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# The derivative of second quantised operators on words

If a family of one-particle operators has at vectors `e (n, i)` the derivative of the operators
`L 0`, `L 1`, `L (-1)`, then its second quantisation has the derivative of these operators at every
word in the creation operators at the `e (n, i)`. The operators `L m` enter only through their
commutators with the modes and their values at the vacuum.
-/

@[expose] public section

namespace CftAnyons.IsFockRep

variable {ι h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- The product rule for a creation operator applied to a vector. -/
private theorem hasDerivAt_fieldCreation (hc : IsFockRep c Ω) {f : ℝ → h} {f' : h} {u : ℝ → F}
    {u' : F} {t : ℝ} (hf : HasDerivAt f f' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ fieldCreation c (f s) (u s))
      (fieldCreation c f' (u t) + fieldCreation c (f t) u') t := by
  let A : h →L[ℝ] (F →L[ℂ] F) :=
    { toFun := fieldCreation c
      map_add' := fieldCreation_add c
      map_smul' := fun r f ↦ by
        rw [← Complex.coe_smul, fieldCreation_smul, Complex.coe_smul, RingHom.id_apply]
      cont := continuous_fieldCreation hc.isSelfAdjoint hc.mul_self }
  exact (((ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).comp A).hasFDerivAt.comp_hasDerivAt t
    hf).clm_apply hu

variable {e : ℕ × ι → h} {D : Submodule ℂ F} {ψ : ι → ℤ → Module.End ℂ D} {L : ℤ → Module.End ℂ D}

omit [CompleteSpace F] in
/-- The commutator of the combination of `L 0`, `L 1`, `L (-1)` with a creation operator. -/
private theorem combination_fieldCreation
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v)
    (hL : ∀ i m k v, L m (ψ i k v) =
      ψ i k (L m v) - ((m : ℂ) / 2 + (k + 1 / 2)) • ψ i (k + m) v)
    (x y z : ℂ) (n : ℕ) (i : ι) (v : D) :
    ((x • L 0 + y • L 1 + z • L (-1)) (ψ i (Int.negSucc n) v) : F) =
      fieldCreation c ((x * (n + 1 / 2)) • e (n, i) + (y * n) • e (n - 1, i) +
        (z * (n + 1)) • e (n + 1, i)) v
      + fieldCreation c (e (n, i)) ((x • L 0 + y • L 1 + z • L (-1)) v : D) := by
  have h₁ (m : ℤ) : L m (ψ i (Int.negSucc n) v) =
      ((n : ℂ) + 1 / 2 - m / 2) • ψ i (Int.negSucc n + m) v + ψ i (Int.negSucc n) (L m v) := by
    rw [hL, sub_eq_neg_add, ← neg_smul]
    congr 2
    push_cast [Int.negSucc_eq]
    ring
  have h₃ : (n : ℂ) • (ψ i (Int.negSucc n + 1) v : F) =
      (n : ℂ) • fieldCreation c (e (n - 1, i)) v := by
    rcases n with - | n
    · simp
    · rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega, hψc, fieldMode_negSucc,
        Nat.add_sub_cancel]
  have h₄ : (ψ i (Int.negSucc n + -1) v : F) = fieldCreation c (e (n + 1, i)) v := by
    rw [show Int.negSucc n + -1 = Int.negSucc (n + 1) by omega, hψc, fieldMode_negSucc]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, h₁, Submodule.coe_add, Submodule.coe_smul,
    add_zero, h₄, fieldCreation_add, fieldCreation_smul, add_apply,
    smul_apply, map_add, map_smul, mul_smul, ← h₃]
  simp only [hψc, fieldMode_negSucc]
  push_cast
  module

/-- The derivative of second quantised operators at a word. On the subspace `D` let the operators
`L m` have the commutators of the Virasoro operators with the modes, and let `L 0`, `L 1` and
`L (-1)` map the vacuum to zero. If the derivative of `t ↦ R t (e (n, i))` at `0` is that of the
combination `x L 0 + y L 1 + z L (-1)`, then so is the derivative of `t ↦ W t w` for every word `w`
in the creation operators. -/
theorem exists_word_hasDerivAt (hc : IsFockRep c Ω)
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v)
    (hL : ∀ i m k v, L m (ψ i k v) =
      ψ i k (L m v) - ((m : ℂ) / 2 + (k + 1 / 2)) • ψ i (k + m) v)
    (hΩ : Ω ∈ D) (hLΩ : ∀ n : ℤ, -1 ≤ n → L n ⟨Ω, hΩ⟩ = 0)
    {R : ℝ → h →L[ℂ] h} {W : ℝ → F →L[ℂ] F}
    (hR : R 0 = 1) (hWΩ : ∀ t, W t Ω = Ω) (hW : ∀ t f, W t * c f = c (R t f) * W t) {x y z : ℂ}
    (hd : ∀ (n : ℕ) (i : ι), HasDerivAt (fun t ↦ R t (e (n, i)))
      (Complex.I • ((x * (n + 1 / 2)) • e (n, i) + (y * n) • e (n - 1, i) +
        (z * (n + 1)) • e (n + 1, i))) 0)
    (l : List (ℕ × ι)) :
    ∃ w : D, (l.map fun p ↦ fieldCreation c (e p)).prod Ω = w ∧ W 0 w = w ∧
      HasDerivAt (fun t ↦ W t w)
        (Complex.I • ((x • L 0 + y • L 1 + z • L (-1)) w : F)) 0 := by
  have hWc (t : ℝ) (f : h) (w : F) :
      W t (fieldCreation c f w) = fieldCreation c (R t f) (W t w) :=
    map_fieldCreation (u := (R t).toLinearMap) (fun g w ↦ DFunLike.congr_fun (hW t g) w) f w
  induction l with
  | nil =>
    refine ⟨⟨Ω, hΩ⟩, by simp, hWΩ 0, ?_⟩
    simpa [hWΩ, hLΩ] using hasDerivAt_const (0 : ℝ) Ω
  | cons p l ih =>
    obtain ⟨n, i⟩ := p
    obtain ⟨w, hw, h₀, h₁⟩ := ih
    have h₂ : (ψ i (Int.negSucc n) w : F) = fieldCreation c (e (n, i)) w := hψc _ _ _
    refine ⟨ψ i (Int.negSucc n) w, by simp [h₂, hw], by simp [h₂, hWc, hR, h₀], ?_⟩
    simp only [h₂, hWc]
    convert hc.hasDerivAt_fieldCreation (hd n i) h₁ using 1
    rw [h₀, hR, one_apply_eq_self, fieldCreation_smul, smul_apply, map_smul, ← smul_add,
      ← combination_fieldCreation hψc hL x y z n i w]

end CftAnyons.IsFockRep
