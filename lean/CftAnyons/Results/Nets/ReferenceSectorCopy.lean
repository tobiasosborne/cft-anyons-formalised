/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocalRigidity
public import CftAnyons.Defs.NetIntertwiner
public import CftAnyons.Defs.PastedRepresentation
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Nets.ReferenceVacuumCopy
import CftAnyons.Results.Nets.SectorLocalisation
import CftAnyons.Results.Nets.ShortArcExtension

/-! # Copies of all sectors in the pasted representation

Module `reference-sector-copy`. A pasted representation contains the vacuum representation. On the
line a sector is an endomorphism localised in the core of one cell, and a unitary in the slot of
this cell implements the endomorphism. So this unitary turns the vacuum copy into a copy of the
sector. Strong additivity and inner continuity extend the intertwiner across infinity. One pasted
representation serves all sectors. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor

namespace CircleNet

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}

/-- Let the net be strongly additive and inner continuous. An operator that intertwines two locally
normal families on the bounded arcs intertwines them on every proper arc.
`module: reference-sector-copy.line` -/
theorem IsLocallyNormalFamily.netIntertwiner_of_line (hadd : A.IsStronglyAdditive)
    (hinner : A.IsInnerContinuous) {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] {ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    {π : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')} (hρ : A.IsLocallyNormalFamily univ ρ)
    (hπ : A.IsLocallyNormalFamily univ π) (S : K →L[ℂ] K')
    (h : ∀ I : ProperArc, I.IsBounded → ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L ρ I a) :
    A.IsNetIntertwiner ρ π S :=
  hρ.intertwiner_of_line_family hadd hinner hπ S h

/-- **Copies of sectors.** A pasted representation along three or more cuts contains every locally
normal family that is unitarily equivalent to the vacuum representation on each proper arc.
`module: reference-sector-copy.exists` -/
theorem IsPasted.exists_sector_isometry {n : ℕ} [NeZero n] {x r : Fin n → ℝ}
    {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π₀ : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hadd : A.IsStronglyAdditive) (hinner : A.IsInnerContinuous) (hHD : A.IsHaagDual)
    (hrigid : A.HasLocalRigidity) (hS : A.HasSpatialSplit)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    (hn : 3 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    (h : A.IsPasted x r W π₀) {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : A.IsLocallyNormalFamily univ π)
    (hloc : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ)) :
    ∃ J : K →ₗᵢ[ℂ] HilbertTensorPow H n, A.IsNetIntertwiner π π₀ J.toContinuousLinearMap := by
  -- The vacuum copy `S`, the sector `ρ` in the core `C` of one cell, and its transporter `u`.
  obtain ⟨S, hSS, hSπ⟩ := h.exists_vacuum_isometry hadd hinner hrigid hS hU hn hx hW
  obtain ⟨lam, hlam, hlamπ⟩ := (h.family.mono (subset_univ {I | I.IsBounded})).exists_line
  obtain ⟨i, hi⟩ := exists_cell_off_infty hx hn
  obtain ⟨C, hC, htrans⟩ := h.exists_cell_transport hadd (by omega) hx hW i hi hlam hlamπ
  obtain ⟨ρ, V, hρ, hρt, hV⟩ := hπ.exists_localised hHD hadd hloc C hC
  obtain ⟨u, hu, hT⟩ := htrans ρ hρ hρt
  let T : unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
    ⟨HilbertTensorPow.place i u, Unitary.map_mem (HilbertTensorPow.place i) hu⟩
  let S' : H →ₗᵢ[ℂ] HilbertTensorPow H n :=
    ⟨S.toLinearMap, S.norm_map_iff_adjoint_comp_self.2 hSS⟩
  refine ⟨(Unitary.linearIsometryEquiv T).toLinearIsometry.comp (S'.comp V.toLinearIsometry),
    hπ.netIntertwiner_of_line hadd hinner h.family _ fun J hJ a ha ↦ ?_⟩
  -- On the line the operator in the slot moves `a` to `ρ a`, which acts on the vacuum copy.
  have hmove : lam a * T.1 = T.1 * lam (ρ a) := by
    rw [← hT J hJ a ha, ← map_star, star_star, ← mul_assoc, ← mul_assoc, ← map_mul,
      Unitary.mul_star_self_of_mem hu, map_one, one_mul]
  obtain ⟨L, hL, hCL, hJL⟩ := ProperArc.exists_bounded_superarc hC hJ
  have hρa := hρ.endo L hL hCL a (A.algebras.monotone hJL ha)
  ext ξ
  change π₀ J a (T.1 (S (V ξ))) = T.1 (S (V (π J a ξ)))
  rw [← hlamπ J hJ ha, hV J hJ a ha]
  refine (DFunLike.congr_fun hmove (S (V ξ))).trans (congrArg T.1 ?_)
  rw [hlamπ L hL hρa]
  exact DFunLike.congr_fun (hSπ L _ hρa) (V ξ)

/-- The trivial net and its vacuum representation satisfy all hypotheses together. -/
example {n : ℕ} [NeZero n] (hn : 3 ≤ n) {x r : Fin n → ℝ} (hx : IsCircleCuts x r)
    (W : Fin n → ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ) {π₀} (h : trivialCircleNet.IsPasted x r W π₀) :
    ∃ J : ℂ →ₗᵢ[ℂ] HilbertTensorPow ℂ n,
      trivialCircleNet.IsNetIntertwiner (fun _ a ↦ a) π₀ J.toContinuousLinearMap :=
  h.exists_sector_isometry trivialCircleNet_isStronglyAdditive trivialCircleNet_isInnerContinuous
    trivialCircleNet_isHaagDual trivialCircleNet_hasLocalRigidity trivialCircleNet_hasSpatialSplit
    (trivialCircleNet_localImplementers _) hn hx
    (fun _ ↦ trivialCircleNet_isTwoCopyTransition _ _ _ _ _)
    (isLocallyNormalFamily_id trivialCircleNet univ) fun _ ↦ ⟨.refl ℂ ℂ, fun _ _ _ ↦ rfl⟩

end CircleNet
end CftAnyons
