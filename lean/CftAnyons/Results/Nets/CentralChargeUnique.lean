/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CentralCharge
public import CftAnyons.Defs.TrivialMobiusNet
import CftAnyons.Results.Nets.CentralChargeModes
import CftAnyons.Results.Nets.FourthDifference
import CftAnyons.Results.Nets.VirasoroGrowth
import CftAnyons.Results.Nets.MobiusDiffeo

/-!
# The central charge of a net is unique

Module `central-charge-unique`. The definition of the central charge allows any extension of the
Möbius representation to the diffeomorphisms and any operators that give its derivatives. The
central charge does not depend on these choices, and it is the same for nets that are unitarily
equivalent with their Möbius representations.

The idea: let `U`, `L` and `U'`, `L'` be two choices. Diffeomorphisms that move only points of
disjoint arcs have commuting implementers, also if one is taken from `U` and the other from `U'`. So the
operators `T(f)` and `T'(g)` commute weakly for `f` and `g` with disjoint supports. With the
vacuum and a vector `w` of energy two this is a condition on the numbers `⟪L (-k) Ω, L' (2 - k) w⟫`
which forces `⟪L (-2) Ω, w⟫ = ⟪L' (-2) Ω, w⟫`. Hence `L (-2) Ω = L' (-2) Ω`, and the central
charge is `2 ‖L (-2) Ω‖ ^ 2`.
-/

public section

open scoped ContDiff

namespace CftAnyons.LocalMobiusNet

attribute [local instance] LieRing.ofAssociativeRing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : LocalMobiusNet H}

/-- **Locality.** Let the velocities `f` and `g` vanish outside of disjoint arcs. Then `T(f)` and
`T'(g)`, which may belong to different extensions of the Möbius representation, commute weakly on
the vectors of finite energy. `module: central-charge-unique.locality` -/
theorem IsInfinitesimalAction.inner_comm {U U' : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    {L L' : ℤ → Module.End ℂ A.finiteEnergySpace} (hU : A.IsDiffeomorphismExtension U)
    (hU' : A.IsDiffeomorphismExtension U') (hL : A.IsInfinitesimalAction U L)
    (hL' : A.IsInfinitesimalAction U' L') {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (pf : ∀ x, f (x + 1) = f x) (pg : ∀ x, g (x + 1) = g x)
    {I J : ProperArc} (hIJ : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)))
    (hI : closure (circleTurnPoint '' {x | f x ≠ 0}) ⊆ (I : Set (OnePoint ℝ)))
    (hJ : closure (circleTurnPoint '' {x | g x ≠ 0}) ⊆ (J : Set (OnePoint ℝ)))
    (v w : A.finiteEnergySpace) :
    ∃ ξ ξ' η η' : H,
      HasSum (fun n : ℤ ↦ (2 * Real.pi * ∫ x in (0 : ℝ)..1, (f x : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * n * x))) • (L n v : H)) ξ ∧
      HasSum (fun n : ℤ ↦ (2 * Real.pi * ∫ x in (0 : ℝ)..1, (g x : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * n * x))) • (L' n v : H)) ξ' ∧
      HasSum (fun n : ℤ ↦ (2 * Real.pi * ∫ x in (0 : ℝ)..1, (f x : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * n * x))) • (L n w : H)) η ∧
      HasSum (fun n : ℤ ↦ (2 * Real.pi * ∫ x in (0 : ℝ)..1, (g x : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * n * x))) • (L' n w : H)) η' ∧
      inner ℂ ξ η' = inner ℂ ξ' η := by
  sorry

/-- **The central charge of a net is unique.** It does not depend on the extension of the Möbius
representation to the diffeomorphisms, nor on the operators that give its derivatives. Neither
irreducibility nor a unique vacuum is assumed. `module: central-charge-unique.main` -/
theorem HasCentralCharge.unique {c c' : ℝ} (h : A.HasCentralCharge c)
    (h' : A.HasCentralCharge c') : c = c' := by
  sorry

/-- A central charge is nonnegative. `module: central-charge-unique.nonneg` -/
theorem HasCentralCharge.nonneg {c : ℝ} (h : A.HasCentralCharge c) : 0 ≤ c := by
  sorry

/-- The central charge is an invariant: a unitary that takes the local algebras of one net to those
of another and intertwines the Möbius representations preserves it. Nothing is asked on the vacuum
vectors. `module: central-charge-unique.invariant` -/
theorem HasCentralCharge.of_equiv {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {B : LocalMobiusNet K} {c : ℝ} (h : A.HasCentralCharge c) (V : H ≃ₗᵢ[ℂ] K)
    (hA : ∀ (I : ProperArc) (a : H →L[ℂ] H), a ∈ A.algebras I ↔
      (V : H →L[ℂ] K) ∘L a ∘L (V.symm : K →L[ℂ] H) ∈ B.algebras I)
    (hU : ∀ (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) (x : H),
      V ((A.U m : H →L[ℂ] H) x) = (B.U m : K →L[ℂ] K) (V x)) : B.HasCentralCharge c := by
  sorry

/-- The trivial net on `ℂ` has the central charge `c` if and only if `c = 0`.
`module: central-charge-unique.trivial` -/
theorem hasCentralCharge_trivialMobiusNet_iff {c : ℝ} :
    trivialMobiusNet.HasCentralCharge c ↔ c = 0 := by
  have h : trivialMobiusNet.HasCentralCharge 0 := by
    refine ⟨fun _ ↦ 1, fun _ ↦ 0, ⟨trivialCircleNet_localImplementers _,
      trivialCircleNet_isProjectivelyContinuous, fun _ _ _ ↦ one_mem _, fun m ↦ ?_⟩, ?_, ?_⟩
    · obtain ⟨g, hg⟩ := exists_circleDiffeo_eq_mobius m
      exact ⟨g, hg, 1, by simp⟩
    · intro m n
      simp
    · refine fun g F _ _ _ ↦ ⟨fun _ ↦ 1, by simp, by simp, fun v ↦ ⟨0, by simp, ?_⟩⟩
      simpa using hasDerivAt_const (0 : ℝ) (v : ℂ)
  exact ⟨fun hc ↦ hc.unique h, fun hc ↦ hc ▸ h⟩

end CftAnyons.LocalMobiusNet
