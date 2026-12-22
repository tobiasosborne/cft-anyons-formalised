/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
public import CftAnyons.Defs.CovariantSector
public import CftAnyons.Defs.ExteriorComparison
public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocalRigidity
public import CftAnyons.Defs.SectorSpins
public import CftAnyons.Defs.SectorVectorCode
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.MovingVacuumDataFine
import CftAnyons.Results.Nets.SectorCodesExist
import CftAnyons.Results.Nets.SectorDataExist
import CftAnyons.Results.Nets.SectorExteriorComparison
import CftAnyons.Results.Nets.SectorSpinsExist

/-! # One code and one finite spin tower for a finite list of sectors

Module `sector-tower-exists`. For each `ℓ < 1` a moving vacuum with sufficiently many equidistant
reference cuts gives one cyclic vector code with codes of all the sectors of a finite list, and one
finite spin tower with finite spins of all of them, such that both have the exterior comparison up
to `ℓ`. The codes over the cuts have the comparison for word bases whose letters are named by the
cuts, and the names of the letters do not matter. -/

@[expose] public section

open ContinuousLinearMap Filter
open scoped InnerProduct Topology

namespace CftAnyons

/-- Support on a set of bins does not depend on the names of the letters. -/
private theorem IsBinSupportedOn.of_letters {ν β γ 𝒟 : Type*} [NormedAddCommGroup 𝒟]
    [InnerProductSpace ℂ 𝒟] {B : HilbertBasis (ν → γ) ℂ 𝒟} {C : HilbertBasis (ν → β) ℂ 𝒟}
    {e : β → γ} (he : Function.Injective e) (hB : ∀ w, B (e ∘ w) = C w) {S : Set ν} {O : 𝒟 →L[ℂ] 𝒟}
    (h : IsBinSupportedOn B S O) : IsBinSupportedOn C S O := by
  classical
  obtain ⟨f, hf⟩ := h
  refine ⟨fun v v' ↦ f (e ∘ v) (e ∘ v'), fun w w' ↦ ?_⟩
  rw [← hB, ← hB, hf]
  simp only [Function.comp_apply, he.eq_iff]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exterior comparison does not depend on the names of the letters. -/
private theorem CircleNet.HasExteriorComparison.of_letters {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {n : ℕ → ℕ} [∀ k, NeZero (n k)] {β γ : ℕ → Type*}
    {𝒟 : ℕ → Type*} [∀ k, NormedAddCommGroup (𝒟 k)] [∀ k, InnerProductSpace ℂ (𝒟 k)]
    {B : ∀ k, HilbertBasis (ZMod (n k) → γ k) ℂ (𝒟 k)}
    {C : ∀ k, HilbertBasis (ZMod (n k) → β k) ℂ (𝒟 k)} {e : ∀ k, β k → γ k}
    (he : ∀ k, Function.Injective (e k)) (hB : ∀ k w, B k (e k ∘ w) = C k w)
    {T₀ : ∀ k, H →L[ℂ] 𝒟 k} {T : ∀ k, K →L[ℂ] 𝒟 k} {ℓ : ℝ}
    (h : A.HasExteriorComparison π B T₀ T ℓ) : A.HasExteriorComparison π C T₀ T ℓ := by
  refine fun I hI ↦ (h I hI).mono (Submodule.span_mono ?_)
  rintro _ ⟨W, ξ, ⟨O, hO, hrun, hlim⟩, hW, rfl⟩
  refine ⟨W, ξ, ⟨O, hO, hrun.mono ?_, hlim⟩, hW, rfl⟩
  rintro k ⟨j, r, hr, hrn, hj, hs⟩
  exact ⟨j, r, hr, hrn, hj, hs.of_letters (he k) (hB k)⟩

/-- **One code and one finite spin tower for a finite list of sectors.** Let a net on a separable
space be rotation covariant, strongly additive, Haag dual, spatially split and locally rigid, with
projectively continuous local implementers of the circle diffeomorphisms and a heat of the vacuum.
For each fixed `ℓ < 1` one code and one tower serve the whole list of covariant sectors and cover
all arcs strictly shorter than `ℓ`. They may depend on `ℓ`.

The code has circuits of depth `8` and width `4` and `8 * 2 ^ k` bins at stage `k`. The tower has
the same bins, depth and width. The injections `σ` and the operators `e` compare the spins with the
words of the code: the lifts of the tower are the compressions of the lifts of the code, and the
encodings of the vacuum and of every sector agree in the limit in norm. Every sector has the
exterior comparison with the vacuum, in the code and in the spins.
`module: sector-tower-exists.exists` -/
theorem CircleNet.exists_sector_tower [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hadd : A.IsStronglyAdditive)
    (hHD : A.IsHaagDual) (hsplit : A.HasSpatialSplit)
    {V : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hV : LocalImplementers A circleDiffeoGroup V)
    (hVc : IsProjectivelyContinuous V) (hrigid : A.HasLocalRigidity)
    {X₀ : H →L[ℂ] H} (hX : NetDynamics A.vacuum R X₀)
    {ι : Type*} [Finite ι] {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    (h : ∀ s, A.IsCovariantSector R (π s) (U s) (X s) (spin s)) {ℓ : ℝ} (hℓ : ℓ < 1) :
    ∃ (C : CyclicVectorCode A R) (S : ∀ s, SectorVectorCode C (π s) (U s) (spin s))
      (F : FiniteSpinTower A R X₀) (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
      (σ : ∀ k, Fin (F.d k) ↪ C.β k) (e : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] C.𝒟 k),
      C.depth = 8 ∧ C.width = 4 ∧ (∀ k, C.n k = 8 * 2 ^ k) ∧ F.n = C.n ∧ F.depth = C.depth ∧
      F.width = C.width ∧ (∀ k, ((F.n k : ℝ)) ^ 2 ≤ F.c k) ∧
      (∀ k x, (R x : H →L[ℂ] H) ∘L F.P k = F.P k ∘L (R x : H →L[ℂ] H)) ∧
      (∀ k, X₀ ∘L F.P k = F.P k ∘L X₀) ∧
      (∀ s k x, (U s x : K s →L[ℂ] K s) ∘L (T s).P k = (T s).P k ∘L (U s x : K s →L[ℂ] K s)) ∧
      (∀ s k, X s ∘L (T s).P k = (T s).P k ∘L X s) ∧
      (∀ k (v : ZMod (F.n k) → Fin (F.d k)) (w : ZMod (C.n k) → C.β k),
        (∀ i : ℕ, w i = σ k (v i)) → e k (spinWordBasis (F.n k) (F.d k) v) = C.basis k w) ∧
      (∀ I J h a k, F.lift I J h a k = (e k)† ∘L C.lift I J h a k ∘L e k) ∧
      Tendsto (fun k ↦ ‖e k ∘L F.T k - C.code k ∘L F.P k‖) atTop (𝓝 0) ∧
      (∀ s, Tendsto (fun k ↦ ‖e k ∘L (T s).T k - (S s).code k ∘L (T s).P k‖) atTop (𝓝 0)) ∧
      (∀ s, A.HasExteriorComparison (π s) C.basis C.code (S s).code ℓ) ∧
      ∀ s, F.HasExteriorComparison (π s) (T s).T ℓ := by
  -- Sufficiently many equidistant reference cuts, for the given `ℓ`.
  obtain ⟨N, hN⟩ := exists_nat_gt (13 / (1 - ℓ))
  obtain ⟨m, hm, h18, hNm⟩ : ∃ m : ℕ, Even m ∧ 18 ≤ m ∧ N ≤ m :=
    ⟨2 * (N + 9), even_two_mul _, by omega, by omega⟩
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hℓm : ℓ + 13 / m < 1 := by
    have h₁ : 13 / (1 - ℓ) < m := hN.trans_le (by exact_mod_cast hNm)
    rw [div_lt_iff₀ (sub_pos.2 hℓ), mul_comm, ← div_lt_iff₀ hm₀] at h₁
    linarith
  obtain ⟨D, rfl, hq, hξ, -⟩ :=
    A.exists_movingVacuumData_of_even hadd hHD hrigid hsplit V hV hVc R hR hm h18
  -- The code of the vacuum and of all the sectors.
  choose E u W hU hJ hW using fun s ↦
    (h s).exists_movingSectorData hadd (hadd.isInnerContinuous hR) hHD D
  obtain ⟨C, S, J, b, -, g, B, ε, hd, hw, hn, -, hg, hB, hcode, hcodeS⟩ :=
    D.exists_sectorVectorCodes hadd (hsplit.isIrreducible hHD) E (fun s ↦ (h s).family)
      (fun s ↦ (h s).irreducible) hU
  have hcomp (s : ι) : A.HasExteriorComparison (π s) C.basis C.code (S s).code ℓ := by
    rw [show C.code = fun k ↦ D.cutCode k b (B k) from funext hcode,
      show (S s).code = fun k ↦ (E s).cutCode k b (B k) from funext (hcodeS s)]
    exact ((E s).hasExteriorComparison h18 hq hξ (hJ s) (hW s) hn hg b B hℓm).of_letters
      (fun k ↦ (ε k).injective) hB
  -- The spins of the vacuum and of all the sectors.
  obtain ⟨F, T, σ, e, hFn, hFd, hFw, hc, hRP, hXP, hUP, hXsP, he, hlift, hT, hTs, hF⟩ :=
    exists_sectorSpins A R X₀ hX C h S
  exact ⟨C, S, F, T, σ, e, hd, hw, hn, hFn, hFd, hFw, hc, hRP, hXP, hUP, hXsP, he, hlift, hT, hTs,
    hcomp, fun s ↦ hF s ℓ (hcomp s)⟩

end CftAnyons
