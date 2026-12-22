/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
public import CftAnyons.Defs.CovariantSector
public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocalRigidity
public import CftAnyons.Defs.MovingSector
public import CftAnyons.Defs.SectorVectorCode
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.CommonCodeLifts
import CftAnyons.Results.Nets.CyclicVectorCodeExists
import CftAnyons.Results.Nets.MovingVacuumDataExists
import CftAnyons.Results.Nets.SectorCutCode
import CftAnyons.Results.Nets.SectorDataExist
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One vector code of a net serves finitely many covariant sectors

Module `sector-codes-exist`. The grids of the code of the cuts are chosen so fine that the
comparison errors of the vacuum and of every sector of a finite list are at most `2⁻ᵏ` at stage `k`.
The circuits refine the fibres of the cuts and do not see the source, and the lifts of the
observables are exact on the codes of all sectors. So the codes of the sectors live on the bins,
the circuits and the lifts of one cyclic vector code. -/

@[expose] public section

namespace CftAnyons

open scoped InnerProduct Topology
open ContinuousLinearMap Filter Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The phase of the spin of one bin. -/
private theorem phase_mul_phase (spin : ℝ) (n : ℕ) :
    Complex.exp (-(2 * Real.pi * (spin / n)) * Complex.I) *
      Complex.exp (2 * Real.pi * (spin * (1 / n : ℝ)) * Complex.I) = 1 := by
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- **One code for the vacuum and finitely many sectors, in explicit form.** Over data of a moving
vacuum for a strongly additive irreducible net on a separable space, let a finite list of
irreducible locally normal families with data of moving sectors be given. There is a cyclic vector
code with circuits of depth `8` and width `4` and with `8 * 2 ^ k` bins at stage `k`, on which every
family has a code. Up to the names of the letters, the code of the vacuum is the code of the cuts,
and the code of a sector is its code over the cuts, for a basis that contains the vacuum.
`module: sector-codes-exist.of_data` -/
theorem MovingVacuumData.exists_sectorVectorCodes {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    [TopologicalSpace.SeparableSpace H]
    (D : MovingVacuumData A R) (hA : A.IsStronglyAdditive) (hirr : A.IsIrreducible)
    {ι : Type*} [Finite ι] {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} (E : ∀ s, MovingSectorData D (π s))
    (hπ : ∀ s, A.IsLocallyNormalFamily univ (π s))
    (hπirr : ∀ s, ∀ T : K s →L[ℂ] K s, (∀ I, ∀ a ∈ A.algebras I, Commute T (π s I a)) →
      ∃ c : ℂ, T = c • 1)
    {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {spin : ι → ℝ}
    (hU : ∀ s (t : ℝ), (U s t : K s →L[ℂ] K s) =
      Complex.exp (2 * Real.pi * (spin s * t) * Complex.I) • ((E s).rot t : K s →L[ℂ] K s)) :
    ∃ (C : CyclicVectorCode A R) (T : ∀ s, SectorVectorCode C (π s) (U s) (spin s))
      (J : Type) (b : HilbertBasis J ℂ H) (j₀ : J) (g : ℕ → ℕ)
      (B : ∀ k, HilbertBasis (ZMod (C.n k) → CutLetter (Fin (cutCount D.m k)) (g k) J) ℂ (C.𝒟 k))
      (e : ∀ k, C.β k ≃ CutLetter (Fin (cutCount D.m k)) (g k) J),
      C.depth = 8 ∧ C.width = 4 ∧ (∀ k, C.n k = 8 * 2 ^ k) ∧ b j₀ = A.vacuum ∧
      (∀ k, 0 < g k ∧ 64 * D.q * 4 ^ k ∣ C.n k * g k) ∧
      (∀ k w, B k (e k ∘ w) = C.basis k w) ∧
      (∀ k, C.code k = D.cutCode k b (B k)) ∧ ∀ s k, (T s).code k = (E s).cutCode k b (B k) := by
  classical
  cases nonempty_fintype ι
  -- From the grid size `N s k` on, the comparison error of the sector `s` is at most `2⁻ᵏ`.
  choose N hN using fun (s : ι) (k : ℕ) ↦
    (E s).exists_refinement_error_le k hA (hπ s) (hπirr s) (δ := (1 / 2) ^ k) (by positivity)
  obtain ⟨C, J, b, j₀, g, B, e, ⟨hd, hw, hn, hb, hg, hB, hcode⟩, hle, href, hlift⟩ :=
    D.exists_explicit_code hA hirr (fun k ↦ Finset.univ.sup fun s ↦ N s k) E fun {I K} h ↦ by
      obtain ⟨k₀, hk₀⟩ := D.exists_common_lifts hA h
      refine ⟨k₀, fun k hk g J 𝒟 _ _ _ b B ↦ ?_⟩
      obtain ⟨Λ, hΛ, hE⟩ := hk₀ k hk rfl b B
      exact ⟨Λ, fun a ↦ ⟨(hΛ a).1, (hΛ a).2.1, (hΛ a).2.2.1, (hΛ a).2.2.2, fun s ↦ hE (E s) a⟩⟩
  have hshift (k : ℕ) : IsBinShift (B k) (C.shift k) := fun w ↦ by
    have h := C.isBinShift k ((e k).symm ∘ w)
    rw [← hB, ← hB] at h
    simpa [Function.comp_def] using h
  refine ⟨C, fun s ↦ {
    code := fun k ↦ (E s).cutCode k b (B k)
    adjoint_comp_code := fun k ↦ (E s).adjoint_comp_cutCode k (hg k).1 (hg k).2 b (B k)
    shift_comp_code := fun k ↦ ?_
    summable := ?_
    tendsto_lift := fun I K h a ↦ ?_ },
    J, b, j₀, g, B, e, hd, hw, hn, hb, hg, hB, hcode, fun _ _ ↦ rfl⟩
  · rw [(E s).shift_comp_cutCode k b (B k) (hshift k), hU, comp_smul, smul_smul, phase_mul_phase,
      one_smul]
  · refine summable_geometric_two.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    obtain ⟨M, hM, hr⟩ := href k
    exact hN s k (C.n_succ k) (hg (k + 1)).1 hM
      ((Finset.le_sup (f := fun s ↦ N s k) (Finset.mem_univ s)).trans (hle k)) (hg (k + 1)).2 b
      (B k) (B (k + 1)) (C.circuit k).op hr
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlift I K h a] with k hk
    rw [hk s, sub_self, norm_zero]

/-- **One code for finitely many covariant sectors.** Let a net on a separable space be rotation
covariant, strongly additive, Haag dual, spatially split and locally rigid, with projectively
continuous local implementers of the circle diffeomorphisms. For every finite list of covariant
sectors there is a cyclic vector code with circuits of depth `8` and width `4` and with `8 * 2 ^ k`
bins at stage `k`, on which every sector of the list has a code with its spin.
`module: sector-codes-exist.net` -/
theorem CircleNet.exists_sectorVectorCodes [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hadd : A.IsStronglyAdditive)
    (hHD : A.IsHaagDual) (hsplit : A.HasSpatialSplit)
    {V : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hV : LocalImplementers A circleDiffeoGroup V)
    (hVc : IsProjectivelyContinuous V) (hrigid : A.HasLocalRigidity)
    {ι : Type*} [Finite ι] {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    (h : ∀ s, A.IsCovariantSector R (π s) (U s) (X s) (spin s)) :
    ∃ C : CyclicVectorCode A R, C.depth = 8 ∧ C.width = 4 ∧ (∀ k, C.n k = 8 * 2 ^ k) ∧
      ∀ s, Nonempty (SectorVectorCode C (π s) (U s) (spin s)) := by
  obtain ⟨D, _⟩ := A.exists_movingVacuumData hadd hHD hrigid hsplit V hV hVc R hR
  choose E _ _ hE _ _ using fun s ↦
    (h s).exists_movingSectorData hadd (hadd.isInnerContinuous hR) hHD D
  obtain ⟨C, T, _, _, _, _, _, _, hd, hw, hn, -⟩ := D.exists_sectorVectorCodes hadd
    (hsplit.isIrreducible hHD) E (fun s ↦ (h s).family) (fun s ↦ (h s).irreducible) hE
  exact ⟨C, hd, hw, hn, fun s ↦ ⟨T s⟩⟩

end CftAnyons
