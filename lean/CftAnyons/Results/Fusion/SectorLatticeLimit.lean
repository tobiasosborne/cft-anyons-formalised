/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.SectorModel
public import CftAnyons.Defs.SectorScalingLimit
public import CftAnyons.Defs.StageRotation
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TwistMatching
import CftAnyons.Results.Carrier.SectorSiteForm
import CftAnyons.Results.Carrier.SectorSpinHeat
import CftAnyons.Results.Fusion.PunctureProjection
import CftAnyons.Results.Fusion.SectorRingHeat
import CftAnyons.Results.Fusion.SectorStageTower
import CftAnyons.Results.Fusion.StageRotation
import CftAnyons.Results.Limits.SectorScalingLimit

/-!
# The lattice half of the theorem for a finite list of sectors

Module `sector-lattice-limit`. For a finite spin tower of a net on the circle, with the spins of
finitely many representations on it, one sequence of local Hamiltonians on the rings of one site has
every representation as an irreducible scaling limit, at the puncture that matches its spin. The
Hamiltonians are asymptotically nonnegative at every puncture, and real times and rotations
converge in every representation. The joint interval algebras are not treated here.

## Main results

* `CategoryTheory.Center.exists_sectorLatticeLimit`: the model and its limits.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap Filter Topology
open NormedSpace (exp)

namespace CategoryTheory.Center

/-- The idle letters of orthonormal letters of the clock are orthonormal copies of the unit and of
the objects of the punctures. -/
private theorem isObjectCopies_idleLetters {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {ζ : ι → Puncture C} (P : SectorProbe ζ) {n R d : ℕ} {X : C}
    {v : ∀ a : SectorLetter ι n R (Fin d), P.trials.obj a.1 ⟶ X} (hv : IsObjectCopies v) :
    IsObjectCopies (idleLetters P v) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨o, _ | s⟩
    · exact hv.1 ⟨.R, ⟨fun _ ↦ o, trivial⟩⟩
    · exact hv.1 ⟨.B0 s, ⟨fun _ ↦ o, trivial⟩⟩
  · rintro ⟨o, _ | s⟩ ⟨o', _ | s'⟩ h
    · refine hv.2 ⟨.R, ⟨fun _ ↦ o, trivial⟩⟩ ⟨.R, ⟨fun _ ↦ o', trivial⟩⟩ fun h' ↦ h ?_
      have h1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h').2)
      exact congrArg (·, none) (congrFun h1 (0 : Fin 1))
    · exact hv.2 ⟨.R, ⟨fun _ ↦ o, trivial⟩⟩ ⟨.B0 s', ⟨fun _ ↦ o', trivial⟩⟩ fun h' ↦
        nomatch congrArg Sigma.fst h'
    · exact hv.2 ⟨.B0 s, ⟨fun _ ↦ o, trivial⟩⟩ ⟨.R, ⟨fun _ ↦ o', trivial⟩⟩ fun h' ↦
        nomatch congrArg Sigma.fst h'
    · refine hv.2 ⟨.B0 s, ⟨fun _ ↦ o, trivial⟩⟩ ⟨.B0 s', ⟨fun _ ↦ o', trivial⟩⟩ fun h' ↦ h ?_
      obtain rfl : s = s' := ClockLetter.B0.inj (congrArg Sigma.fst h')
      have h1 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h').2)
      exact congrArg (·, some s) (congrFun h1 (0 : Fin 1))

/-- The lattice half of the theorem for a finite list of sectors. For a finite spin tower of a net
with at least two bins, the spins of finitely many representations on it, punctures that match these
spins, a probe and a schedule, there is one lattice model such that at the puncture of every sector
its Hamiltonians have that representation as irreducible scaling limit. They are bounded below by
`-ε` at every puncture from some stage on, and their real time evolutions and the rotations by whole
groups converge in every representation. `module: sector-lattice-limit.limit` -/
theorem exists_sectorLatticeLimit {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)] {ζ : ι → Puncture C}
    (P : SectorProbe ζ)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    (F : FiniteSpinTower A Rot X₀)
    (hn : 2 ≤ F.n 0)
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    (hU : ∀ s x y, U s (x + y) = U s x * U s y)
    (hUc : ∀ s (ξ : K s), Continuous fun x ↦ (U s x : K s →L[ℂ] K s) ξ)
    {X : ∀ s, K s →L[ℂ] K s}
    (hX : ∀ s (t : ℝ), 0 < t → extendedTraceNorm (X s ^ t) ≠ ⊤)
    {spin : ι → ℝ} (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
    (hζ : IsTwistMatching ζ spin)
    (W : SectorSchedule D.obj.1 P F.n F.d F.c) :
    ∃ (𝓛 : SectorModel D.obj.1 D'.obj.1 P F T W)
      (G : ι → Type v) (_ : ∀ s, NormedAddCommGroup (G s)) (_ : ∀ s, InnerProductSpace ℂ (G s))
      (_ : ∀ s, CompleteSpace (G s))
      (j : ∀ s k, RingSpace (ζ s).obj.obj (ζ s).dual D.obj.1 (W.size k) →ₗᵢ[ℂ] G s)
      (J : ∀ s, K s →ₗᵢ[ℂ] G s)
      (σ : ∀ s k, StageAlgebra C D.obj.1 (W.size k) →⋆ₐ[ℂ] (G s →L[ℂ] G s)),
      (∀ s, IsSectorScalingLimit (O := 𝓛.obs s) 𝓛.h (X s) (j s) (J s) (σ s)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ p : Puncture C,
        -ε • (1 : RingSpace p.obj.obj p.dual D.obj.1 (W.size k) →L[ℂ] _) ≤
          stagePunctureProjection p D.obj.1 _ (𝓛.h k)) ∧
      (∀ s (t₀ : ℝ) (ξ : K s) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ t₀ →
        ‖σ s k (exp (((t : ℂ) * Complex.I) • 𝓛.h k)) (J s ξ) - J s (stripUnitary (X s) t ξ)‖ < ε) ∧
      ∃ ρ : ∀ k, unitary (StageAlgebra C D.obj.1 (W.size k)),
        (∀ k, IsStageRotation D.obj.1 D'.obj.1 _ (ρ k)) ∧
        ∀ s (q : ℕ → ℤ) (u : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / F.n k)) atTop (𝓝 u) → ∀ ξ,
          Tendsto (fun k ↦ σ s k
            (((ρ k ^ (W.R k * W.m k)) ^ q k : unitary (StageAlgebra C D.obj.1 (W.size k))) :
            StageAlgebra C D.obj.1 (W.size k)) (J s ξ)) atTop
            (𝓝 (J s ((U s u : K s →L[ℂ] K s) ξ))) := by
  have hn2 (k) : 2 ≤ F.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [F.n_succ]; omega
  have hR (k) : NeZero (W.R k) := ⟨by have := W.two_le_R k; omega⟩
  have hm (k) : NeZero (W.m k) := ⟨(W.m_pos k).ne'⟩
  have hM (k) : NeZero (W.size k) := ⟨(W.size_pos k).ne'⟩
  have h4 (k) : 4 ≤ F.n k * W.R k := Nat.mul_le_mul (hn2 k) (W.two_le_R k)
  have hsize (k) : 2 * W.m k + (W.size k - 2 * W.m k) = W.size k := by
    refine Nat.add_sub_of_le ?_
    rw [SectorSchedule.size, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by linarith [h4 k])
  obtain ⟨S, α, hα, hV, hΛ, hVC, hDG, L, hL⟩ := exists_sectorStageTower D D' hD i hi F T hζ W.R W.m
    W.R_dvd W.size_lt (fun k ↦ idleLetters P (W.letters k))
    fun k ↦ isObjectCopies_idleLetters P (W.isObjectCopies k)
  have hex (k) := exists_isSectorSiteHamiltonian D.obj.1 D'.obj.1
    (two_pos.trans_le (W.two_le_R k)) (W.two_le k) (by linarith [h4 k]) (W.m_pos k)
    (Nat.mul_assoc _ _ _) (hsize k) (W.letters k) (fun s ↦ markPhase (spin s) (F.n k * W.R k))
    (K := fun s ↦ (T s).E k) fun s ↦ .of_nonneg ((T s).E_nonneg k)
  choose h hh hsa x hx using hex
  let 𝓛 : SectorModel D.obj.1 D'.obj.1 P F T W :=
    { tower := S, α := α, injective_α := hα, intertwine := hV, V_eq := hDG, loc := L, arc_eq := hL
      h := h, Λ_eq := hΛ, V_comp := hVC, isSelfAdjoint := hsa, isSiteHamiltonian := hh
      terms := fun k ↦ ⟨hsize k, x k, hx k⟩
      period := fun k p ↦ (hh k).period (F.isBinShift k) (fun s ↦ (T s).shift_comp_E k) p }
  have hX1 (s) : extendedTraceNorm (X s) ≠ ⊤ := by
    have := hX s 1 one_pos
    rwa [CFC.rpow_one (X s) (T s).heat_facts.1] at this
  have hlim (s) := exists_isSectorScalingLimit (O := 𝓛.obs s)
    (fun k ↦ stagePunctureProjection_surjective (ζ s) (hζ.simple s) (hζ.ne_zero s) D.obj.1 _)
    h (T s).heat_facts.1 (T s).heat_facts.2.1 (hX s)
    (fun t ht ↦ by simpa only [𝓛.Λ_eq] using sectorSite_heat T W hn hh hζ s (hX s) ht)
    (fun t ht ↦ sectorSite_bound T W hn hh hsa ht.le)
  choose G i1 i2 i3 j J σ Q using hlim
  have hρ (k) := (exists_stageRotation D.obj.1 D'.obj.1 (W.size k)).exists
  choose ρ hρ using hρ
  refine ⟨𝓛, G, i1, i2, i3, j, J, σ, Q, fun ε hε ↦ sectorSite_lower T W hn hh hsa hε,
    fun s t₀ ξ ε hε ↦ ?_, ρ, hρ, fun s q u hq ξ ↦ ?_⟩
  · obtain ⟨h0, h1, h2⟩ := (T s).heat_facts
    exact ((Q s).tendsto_evolution hsa h0 h1 h2 (hX1 s) t₀ ξ hε).mono fun k hk t ht ↦ (hk t ht).2
  · refine ((Q s).tendsto_rotation (hU s) (hUc s) (fun k ↦ ρ k ^ (W.R k * W.m k))
      (fun k ↦ 1 / F.n k) (fun k ↦ ?_) q u hq ξ).2
    have h2 : stagePunctureProjection (ζ s) D.obj.1 (W.size k) (ρ k : StageAlgebra C D.obj.1 _) =
        ringOp (ζ s).dual (ringRotation (ζ s).obj.obj D.obj.1 D'.obj.1 (W.size k)).toLinearMap := by
      rw [stagePunctureProjection_apply]
      exact hρ k (ζ s)
    change stagePunctureProjection (ζ s) D.obj.1 _ ((ρ k ^ (W.R k * W.m k) : unitary _) :
      StageAlgebra C D.obj.1 _) ∘L (S s).Λ k = (S s).Λ k ∘L _
    rw [SubmonoidClass.coe_pow, map_pow, h2, hΛ]
    exact sectorSite_rotation T W hζ s k

end CategoryTheory.Center
