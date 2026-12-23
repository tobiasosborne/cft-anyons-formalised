/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermionModes
public import CftAnyons.Defs.FockModes
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import CftAnyons.Results.Fermion.FermionVirasoro
import CftAnyons.Results.Fermion.FockModes

/-!
# Derivatives of second quantised operators on the vectors of finite energy

If a family of one-particle operators has at the vectors of a Hilbert basis the derivative of the
operators `L 0`, `L 1`, `L (-1)`, then its second quantisation has the derivative of these operators
at every vector of finite energy.
-/

@[expose] public section

namespace CftAnyons.IsFockRep

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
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

omit [CompleteSpace F] in
/-- The commutator of the combination of `L 0`, `L 1`, `L (-1)` with a creation operator. -/
private theorem virasoro_fieldCreation {e : ℕ → h}
    {ψ : ℤ → Module.End ℂ (finiteModeSpace (fieldMode c e))}
    (hψ : IsFermionModes 1 ψ) (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v) (x y z : ℂ) (n : ℕ)
    (v : finiteModeSpace (fieldMode c e)) :
    (((x • hψ.virasoro 0 + y • hψ.virasoro 1 + z • hψ.virasoro (-1)) (ψ (Int.negSucc n) v) :
      finiteModeSpace (fieldMode c e)) : F) =
      fieldCreation c ((x * (n + 1 / 2)) • e n + (y * n) • e (n - 1) + (z * (n + 1)) • e (n + 1)) v
      + fieldCreation c (e n)
        ((x • hψ.virasoro 0 + y • hψ.virasoro 1 + z • hψ.virasoro (-1)) v :
          finiteModeSpace (fieldMode c e)) := by
  have h₁ (m : ℤ) : hψ.virasoro m (ψ (Int.negSucc n) v) =
      ((n : ℂ) + 1 / 2 - m / 2) • ψ (Int.negSucc n + m) v +
        ψ (Int.negSucc n) (hψ.virasoro m v) := by
    have h₂ := DFunLike.congr_fun (hψ.lie_virasoro_mode m (Int.negSucc n)) v
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      LinearMap.smul_apply] at h₂
    rw [eq_add_of_sub_eq h₂]
    congr 2
    push_cast [Int.negSucc_eq]
    ring
  have h₃ : (n : ℂ) • (ψ (Int.negSucc n + 1) v : F) = (n : ℂ) • fieldCreation c (e (n - 1)) v := by
    rcases n with - | n
    · simp
    · rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega, hψc, fieldMode_negSucc,
        Nat.add_sub_cancel]
  have h₄ : (ψ (Int.negSucc n + -1) v : F) = fieldCreation c (e (n + 1)) v := by
    rw [show Int.negSucc n + -1 = Int.negSucc (n + 1) by omega, hψc, fieldMode_negSucc]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, h₁, Submodule.coe_add, Submodule.coe_smul,
    add_zero, h₄, fieldCreation_add, fieldCreation_smul, add_apply,
    smul_apply, map_add, map_smul, mul_smul, ← h₃]
  simp only [hψc, fieldMode_negSucc]
  push_cast
  module

/-- Let `e` be a Hilbert basis of the one-particle space, `R t` operators on this space with
`R 0 = 1`, and `W t` operators on the Fock space that fix the vacuum and intertwine the field with
`R t`. If the derivative of `t ↦ R t eₙ` at `0` is
`i (x (n + 1 / 2) eₙ + y n eₙ₋₁ + z (n + 1) eₙ₊₁)` for every `n`, then the derivative of `t ↦ W t v`
at `0` is `i (x L 0 + y L 1 + z L (-1)) v` for every `v` of finite energy. That such `W t` exist
forces `R t` to be isometric, so `x` is real and `z` is the conjugate of `y`.
`module: fock-generators.main` -/
theorem hasDerivAt_of_intertwine (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h)
    {ψ : ℤ → Module.End ℂ (finiteModeSpace (fieldMode c e))}
    (hψ : IsFermionModes 1 ψ)
    (hψc : ∀ k v, (ψ k v : F) = fieldMode c e k v)
    {R : ℝ → h →L[ℂ] h} {W : ℝ → F →L[ℂ] F}
    (hR : R 0 = 1) (hWΩ : ∀ t, W t Ω = Ω) (hW : ∀ t f, W t * c f = c (R t f) * W t) {x y z : ℂ}
    (hd : ∀ n : ℕ, HasDerivAt (fun t ↦ R t (e n))
      (Complex.I • ((x * (n + 1 / 2)) • e n + (y * n) • e (n - 1) +
        (z * (n + 1)) • e (n + 1))) 0)
    (v : finiteModeSpace (fieldMode c e)) :
    HasDerivAt (fun t ↦ W t v) (Complex.I • ((x • hψ.virasoro 0 v + y • hψ.virasoro 1 v +
      z • hψ.virasoro (-1) v : finiteModeSpace (fieldMode c e)) : F)) 0 := by
  let D := finiteModeSpace (fieldMode c e)
  let T : Module.End ℂ D := x • hψ.virasoro 0 + y • hψ.virasoro 1 + z • hψ.virasoro (-1)
  change HasDerivAt (fun t ↦ W t v) (Complex.I • (T v : F)) 0
  have hWc (t : ℝ) (f : h) (w : F) :
      W t (fieldCreation c f w) = fieldCreation c (R t f) (W t w) :=
    map_fieldCreation (u := (R t).toLinearMap) (fun g w ↦ DFunLike.congr_fun (hW t g) w) f w
  obtain ⟨-, -, -, -, hΩ, hΩ₀⟩ := hc.exists_isFermionModes e.orthonormal
  have hTΩ : T ⟨Ω, hΩ⟩ = 0 := by
    obtain ⟨h₁, h₂, h₃⟩ := hψ.virasoro_vacuum (Ω := ⟨Ω, hΩ⟩) fun k hk ↦
      Subtype.ext ((hψc k _).trans (hΩ₀ k (by omega)))
    simp [T, h₁ 1 le_rfl, h₂, h₃ odd_one]
  -- the claim for a word, together with the value at `0`
  have hword (l : List ℕ) : ∃ w : D, (l.map fun n ↦ fieldCreation c (e n)).prod Ω = w ∧
      W 0 w = w ∧ HasDerivAt (fun t ↦ W t w) (Complex.I • (T w : F)) 0 := by
    induction l with
    | nil =>
      refine ⟨⟨Ω, hΩ⟩, by simp, hWΩ 0, ?_⟩
      simpa [hWΩ, hTΩ] using hasDerivAt_const (0 : ℝ) Ω
    | cons n l ih =>
      obtain ⟨w, hw, h₀, h₁⟩ := ih
      have h₂ : (ψ (Int.negSucc n) w : F) = fieldCreation c (e n) w := hψc _ _
      refine ⟨ψ (Int.negSucc n) w, by simp [h₂, hw], by simp [h₂, hWc, hR, h₀], ?_⟩
      simp only [h₂, hWc]
      convert hc.hasDerivAt_fieldCreation (hd n) h₁ using 1
      rw [h₀, hR, one_apply_eq_self, fieldCreation_smul, smul_apply, map_smul, ← smul_add,
        ← virasoro_fieldCreation hψ hψc x y z n w]
  obtain ⟨v, hv⟩ := v
  have hv' := hv
  rw [hc.finiteModeSpace_eq_span e] at hv'
  induction hv' using Submodule.span_induction with
  | mem v hv' =>
    obtain ⟨l, rfl⟩ := hv'
    obtain ⟨w, hw, -, h₁⟩ := hword l
    obtain rfl : w = ⟨_, hv⟩ := Subtype.ext hw.symm
    exact h₁
  | zero =>
    have h₁ : T ⟨0, hv⟩ = 0 := map_zero T
    simpa [h₁] using hasDerivAt_const (0 : ℝ) (0 : F)
  | add v w hv₁ hw₁ h₁ h₂ =>
    rw [← hc.finiteModeSpace_eq_span e] at hv₁ hw₁
    have h₃ := (h₁ hv₁).add (h₂ hw₁)
    rw [← smul_add, ← Submodule.coe_add, ← map_add] at h₃
    simpa [Pi.add_def] using h₃
  | smul a v hv₁ h₁ =>
    rw [← hc.finiteModeSpace_eq_span e] at hv₁
    have h₃ := (h₁ hv₁).const_smul a
    rw [smul_comm, ← Submodule.coe_smul, ← map_smul] at h₃
    simpa [Pi.smul_def] using h₃

end CftAnyons.IsFockRep
