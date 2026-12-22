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
public import CftAnyons.Defs.VacuumIntertwiner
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

/-- Let infinity lie off the closure of cell `i` enlarged by the middles at its two ends, and let
`S` be an intertwiner from the vacuum. A family that is unitarily equivalent to the vacuum on each
proper arc has the intertwiner `Place_i(u) S V` into the pasted representation, for a unitary `u`
and a unitary `V` that trivialises the family on every proper arc disjoint from the core.
Auxiliary to `module: reference-sector-copy.exists` and `module: sector-cell-copy.exists`. -/
theorem IsPasted.exists_core_sector_intertwiner {n : ℕ} [NeZero n] {x r : Fin n → ℝ}
    {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π₀ : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hadd : A.IsStronglyAdditive) (hinner : A.IsInnerContinuous) (hHD : A.IsHaagDual)
    (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    (h : A.IsPasted x r W π₀) (i : Fin n)
    (hi : OnePoint.infty ∉ circleTurnPoint '' Icc (x i - r i) (nextCut x i + r (i + 1)))
    {S : H →L[ℂ] HilbertTensorPow H n} (hS : A.IsVacuumIntertwiner π₀ S)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalFamily univ π)
    (hloc : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ)) :
    ∃ (u : unitary (H →L[ℂ] H)) (V : K ≃ₗᵢ[ℂ] H),
      (∀ I : ProperArc, Disjoint (I : Set (OnePoint ℝ))
          (circleTurnPoint '' Ioo (x i + r i) (nextCut x i - r (i + 1))) →
        ∀ a ∈ A.algebras I, ∀ ξ, V (π I a ξ) = a (V ξ)) ∧
      A.IsNetIntertwiner π π₀ (HilbertTensorPow.place i (u : H →L[ℂ] H) ∘L S ∘L
        (V.toContinuousLinearEquiv : K →L[ℂ] H)) := by
  -- The sector `ρ` in the core `C` of the cell, and its transporter `u`.
  obtain ⟨lam, hlam, hlamπ⟩ := (h.family.mono (subset_univ {I | I.IsBounded})).exists_line
  obtain ⟨C, hC, hCi, htrans⟩ := h.exists_cell_transport hadd hn hx hW i hi hlam hlamπ
  obtain ⟨ρ, V, hρ, hρt, hV, htriv⟩ := hπ.exists_localised_trivial_off hHD hadd hloc C hC
  obtain ⟨u, hu, hT⟩ := htrans ρ hρ hρt
  refine ⟨⟨u, hu⟩, V, fun I hI ↦ htriv I (hCi ▸ hI),
    hπ.netIntertwiner_of_line hadd hinner h.family _ fun J hJ a ha ↦ ?_⟩
  -- On the line the operator in the slot moves `a` to `ρ a`, which acts on the vacuum copy.
  have hmove : lam a * HilbertTensorPow.place i u = HilbertTensorPow.place i u * lam (ρ a) := by
    rw [← hT J hJ a ha, ← map_star, star_star, ← mul_assoc, ← mul_assoc, ← map_mul,
      Unitary.mul_star_self_of_mem hu, map_one, one_mul]
  obtain ⟨L, hL, hCL, hJL⟩ := ProperArc.exists_bounded_superarc hC hJ
  have hρa := hρ.endo L hL hCL a (A.algebras.monotone hJL ha)
  ext ξ
  change π₀ J a (HilbertTensorPow.place i u (S (V ξ))) =
    HilbertTensorPow.place i u (S (V (π J a ξ)))
  rw [← hlamπ J hJ ha, hV J hJ a ha]
  refine (DFunLike.congr_fun hmove (S (V ξ))).trans (congrArg (HilbertTensorPow.place i u) ?_)
  rw [hlamπ L hL hρa]
  exact DFunLike.congr_fun (hS L _ hρa) (V ξ)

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
  obtain ⟨S, hSS, hSπ⟩ := h.exists_vacuum_isometry hadd hinner hrigid hS hU hn hx hW
  obtain ⟨i, hi⟩ := exists_cell_off_infty hx hn
  obtain ⟨u, V, -, hT⟩ := h.exists_core_sector_intertwiner hadd hinner hHD (by omega) hx hW i hi
    hSπ hπ hloc
  let T : unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
    ⟨HilbertTensorPow.place i u, Unitary.map_mem (HilbertTensorPow.place i) u.2⟩
  let S' : H →ₗᵢ[ℂ] HilbertTensorPow H n :=
    ⟨S.toLinearMap, S.norm_map_iff_adjoint_comp_self.2 hSS⟩
  exact ⟨(Unitary.linearIsometryEquiv T).toLinearIsometry.comp (S'.comp V.toLinearIsometry), hT⟩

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
