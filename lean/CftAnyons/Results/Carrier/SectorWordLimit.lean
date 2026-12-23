/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.TraceNorm
public import CftAnyons.Defs.TrialTest
import CftAnyons.ForMathlib.IsometryTransfer
import CftAnyons.Results.Carrier.SectorWordLimit.Constants
import CftAnyons.Results.Carrier.SectorWordLimit.Puncture
import CftAnyons.Results.Carrier.SectorWordLimit.Transfer
import CftAnyons.Results.Carrier.SparseCode
import CftAnyons.Results.Carrier.SparseProgram

/-!
# The heat, the evolution and the band of the ring Hamiltonian at a listed puncture

At a puncture that one trial alone selects, the ring Hamiltonian of the energies `K q` behaves like
the energy `K q₀` on the spin words. The error depends on the number `N` of cells only through a
threshold that comes from the given numbers.

## Main results

* `CategoryTheory.Center.exists_traceNorm_exp_sectorHamiltonian_sub_le`: the heat.
* `CategoryTheory.Center.exists_norm_exp_sectorHamiltonian_comp_sub_le`: the evolution.
* `CategoryTheory.Center.exists_sectorHamiltonian_band`: the low band.
-/

public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing ContinuousLinearMap Module CftAnyons
  CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProduct InnerProductSpace TensorProduct

namespace CategoryTheory.Center

/-- A bound of order `1 / N` is small for large `N`. -/
private theorem exists_div_threshold (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ N : ℕ, m ≤ N → c / N ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge (c / ε)
  refine ⟨m, fun N hN ↦ ?_⟩
  rcases N.eq_zero_or_pos with rfl | h0
  · simpa using hε.le
  · have h0' : (0 : ℝ) < N := Nat.cast_pos.2 h0
    rw [div_le_iff₀ h0', mul_comm, ← div_le_iff₀ hε]
    exact hm.trans (Nat.cast_le.2 hN)

/-- The projection to a subspace, written with an equal subspace. -/
private theorem subtypeL_comp_adjoint_of_eq {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {A B : Submodule ℂ S} (h : A = B) :
    A.subtypeL ∘L adjoint A.subtypeL = B.subtypeL ∘L B.orthogonalProjectionOnto := by
  subst h
  rw [Submodule.adjoint_subtypeL]

/-- The dimension of a space that an isometry embeds. -/
private theorem finrank_le_of_adjoint_comp {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] {J : F →L[ℂ] G} (hJ : adjoint J ∘L J = 1) :
    finrank ℂ F ≤ finrank ℂ G :=
  LinearMap.finrank_le_finrank_of_injective (f := J.toLinearMap) fun x y h ↦ by
    have e := congrArg (adjoint J) h
    exact (DFunLike.congr_fun hJ x).symm.trans (e.trans (DFunLike.congr_fun hJ y))

/-- A number whose logarithm is at most `x`. -/
private theorem natCast_le_exp {m : ℕ} {x : ℝ} (h : Real.log m ≤ x) : (m : ℝ) ≤ Real.exp x := by
  rcases m.eq_zero_or_pos with rfl | h0
  · simpa using (Real.exp_pos x).le
  · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 h0)).1 h

/-- The excess of the sparse words over the spin words at the time `t`. -/
private theorem sparse_excess_le' {n R d : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) (hd : d ^ n ≤ n * R)
    {t : ℝ} (ht : 0 < t) :
    ((R : ℝ) - 1) * d ^ n * Real.exp (-t * (n * R : ℕ)) ≤ 48 / t ^ 3 / (n * R : ℕ) := by
  refine le_trans ?_ ((Selector.sparse_excess_le hn hR hd ht).trans_eq (by rw [div_div]))
  have hR' : (0 : ℝ) ≤ R - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hR)
  have hN : (0 : ℝ) ≤ (n * R : ℕ) := Nat.cast_nonneg _
  gcongr
  nlinarith

/-- At a puncture that exactly one trial selects, the heat of the ring Hamiltonian of the energies
`K q` is the heat of `K q₀` on the spin words up to `ε` in trace norm, if the ring has at least `N₀`
cells. `N₀` depends on the five numbers only, not on the trials, the site, the letters or the
puncture. The phase `p q₀ ^ N` is the `inverseTwist` of the puncture. That this scalar is the
inverse of the ribbon twist is not proved. `module: sector-word-limit.heat` -/
theorem exists_traceNorm_exp_sectorHamiltonian_sub_le {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ t c₀ Mtr ε : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a')
      (_ : Real.log (Module.finrank ℂ (RingSpace z a' X (n * R))) ≤ ((n * R : ℕ) : ℝ) ^ 2)
      (_ : -c₀ • 1 ≤ K q₀)
      (_ : (LinearMap.trace ℂ (SpinWords n d)
        (NormedSpace.exp (-(t / 2) • K q₀) : SpinWords n d →L[ℂ] SpinWords n d)).re ≤ Mtr),
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let D := sectorComparison z a' X v (by omega) p q₀ f₀
      traceNorm (NormedSpace.exp (-t • H) - D ∘L NormedSpace.exp (-t • K q₀) ∘L adjoint D) ≤ ε := by
  obtain ⟨n₀, A, h8, hA, hbd⟩ := exists_wordSector_bounds (C := C) hσ
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (8 / t)
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge A
  let r := max c₀ 0
  let τ := max Mtr 0 + 48 / (t / 2) ^ 3
  have hτ : 0 ≤ τ := by positivity
  obtain ⟨m₃, hm₃⟩ := exists_div_threshold
    ((1 + A * (t * Real.exp (t * (r / 2 + 1)) + 2 * Real.exp (t * r / 2)) * τ) + 48 / t ^ 3 + 1) hε
  refine ⟨max (max n₀ m₁) (max m₂ m₃), ?_⟩
  intro Q _ T c' _ _ X X' _ _ n R d _ _ hn hR h hN hd v hv p hp K hK hKN z hz a' _ _ hgap q₀ f₀ hsel
    hphase hdim hKc hKt H D
  obtain ⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩ : (n₀ ≤ n * R ∧ m₁ ≤ n * R) ∧ m₂ ≤ n * R ∧ m₃ ≤ n * R := by
    simpa only [max_le_iff] using hN
  have hR0 : 0 < R := by omega
  have hN8 : (8 : ℝ) ≤ (n * R : ℕ) := Nat.ofNat_le_cast.2 (h8.trans hN₀)
  have hNt : 8 / t ≤ (n * R : ℕ) := hm₁.trans (Nat.cast_le.2 hN₁)
  obtain ⟨F, _, _, _, J, L, Y, Φ, hY, hH, hJ, hHJ, hfl, hΦ, hD, hheat, -⟩ :=
    hbd T c' X X' hn hR h hN₀ v hv p hp K hK hKN z hz a' hgap q₀ f₀ hsel hphase
  have hB := programOnData_energy hR0 (hK q₀)
  have hP := subtypeL_comp_adjoint_of_eq hY
  have hexp := natCast_le_exp hdim
  have hYP := subtypeL_comp_adjoint_subtypeL Y
  have hPB := (congrArg (· ∘L programOnData hR0 (K q₀)) hP).trans hB.2.1
  have hBP := (congrArg (programOnData hR0 (K q₀) ∘L ·) hP).trans hB.2.2.1
  have hbot := neg_smul_proj_le hYP.1 hYP.2 hPB hBP (hB.2.2.2.2.2 r (le_max_right _ _)
    ((neg_smul_one_mono (le_max_left _ _)).trans hKc))
  have hN1 : (1 : ℝ) ≤ (n * R : ℕ) := by linarith
  have htr : (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)))
      (NormedSpace.exp (-(t / 2) • programOnData hR0 (K q₀)) :
        EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)) →L[ℂ] _)).re -
      ((finrank ℂ (EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))) : ℝ) - finrank ℂ Y) ≤ τ := by
    rw [hY, trace_exp_sub_finrank _ _ _ hB.2.2.1]
    refine (traceNorm_exp_programOnData_sub hR0 (hK q₀) (t / 2)).2.trans_le (add_le_add
      (hKt.trans (le_max_left _ _)) ((sparse_excess_le' (by omega) hR0 hd (half_pos ht)).trans ?_))
    exact div_le_self (by positivity) hN1
  have h₁ := hheat ht hNt (hm₂.trans (Nat.cast_le.2 hN₂)) hbot
    ((Nat.cast_le.2 (finrank_le_of_adjoint_comp hJ)).trans hexp) htr hτ
  have h₂ := (traceNorm_exp_programOnData_sub hR0 (hK q₀) t).1.trans_le
    (sparse_excess_le' (by omega) hR0 hd ht)
  rw [← hP] at h₂
  have h₃ := (Selector.traceNorm_exp_comp_off_range_le hH hHJ hJ hfl ht.le).trans
    (Selector.dim_mul_exp_le hN8 ht hNt hexp le_rfl)
  have hΨP : (Φ ∘L adjoint Y.subtypeL) ∘L (Y.subtypeL ∘L adjoint Y.subtypeL) =
      Φ ∘L adjoint Y.subtypeL := by
    calc _ = Φ ∘L (adjoint Y.subtypeL ∘L Y.subtypeL) ∘L adjoint Y.subtypeL := rfl
      _ = _ := by rw [adjoint_subtypeL_comp_subtypeL]; rfl
  have key := Selector.traceNorm_heat_transfer hHJ hJ
    (opNorm_comp_le_one hΦ (opNorm_adjoint_subtypeL_le Y)) hΨP h₁ h₂ h₃
  rw [← hD] at key
  refine key.trans (le_trans (le_of_eq ?_) (hm₃ _ hN₃))
  ring

/-- At a puncture that exactly one trial selects, the unitary evolution of the ring Hamiltonian on
the range of the idle comparison is the evolution of `K q₀` on the spin words up to `ε` in norm,
uniformly for `|t| ≤ T₀`. `module: sector-word-limit.evolution` -/
theorem exists_norm_exp_sectorHamiltonian_comp_sub_le {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ T₀ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a') (t : ℝ) (_ : |t| ≤ T₀),
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let D := sectorComparison z a' X v (by omega) p q₀ f₀
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) ∘L D -
        D ∘L NormedSpace.exp (((t : ℂ) * Complex.I) • K q₀)‖ ≤ ε := by
  obtain ⟨n₀, A, h8, hA, hbd⟩ := exists_wordSector_bounds (C := C) hσ
  obtain ⟨m, hm⟩ := exists_div_threshold (A * (2 + T₀)) hε
  refine ⟨max n₀ m, ?_⟩
  intro Q _ T c' _ _ X X' _ _ n R d _ _ hn hR h hN hd v hv p hp K hK hKN z hz a' _ _ hgap q₀ f₀ hsel
    hphase t ht H D
  obtain ⟨F, _, _, _, J, L, Y, Φ, hY, hH, hJ, hHJ, hfl, hΦ, hD, -, hevol, -⟩ :=
    hbd T c' X X' hn hR h ((le_max_left _ _).trans hN) v hv p hp K hK hKN z hz a' hgap q₀ f₀ hsel
      hphase
  have key := Selector.norm_evolution_transfer hHJ hJ (sparseInsert_isometry _).1
    (programOnData_energy (show 0 < R by omega) (hK q₀)).2.2.2.1 (hevol t)
  rw [← hD] at key
  refine key.trans (le_trans ?_ (hm _ ((le_max_right _ _).trans hN)))
  gcongr

/-- At a puncture that exactly one trial selects, the ring Hamiltonian has an invariant band, the
range of an isometry `W` of the sparse code, which is close to the idle comparison. On it the matrix
elements are those of the program operator of `K q₀` up to `ε`, and on the complement the
Hamiltonian is at least `N ^ 36 / 4`. `module: sector-word-limit.band` -/
theorem exists_sectorHamiltonian_band {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a'),
      let B := programOnData (show 0 < R by omega) (K q₀)
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let E := sparsePrefixSpace n R (Fin d) (n * R)
      haveI : CompleteSpace E := FiniteDimensional.completeSpace ℂ _
      ∃ W : E →ₗᵢ[ℂ] RingSpace z a' X (n * R),
        (∀ x, H (W x) ∈ LinearMap.range W.toLinearMap) ∧
        ‖W.toContinuousLinearMap ∘L E.orthogonalProjectionOnto ∘L sparseInsert n R d ⟨0, by omega⟩ -
          sectorComparison z a' X v (by omega) p q₀ f₀‖ ≤ ε ∧
        (∀ x y : E, ‖⟪W x, H (W y)⟫_ℂ -
          ⟪(x : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))), B y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) ∧
        ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ,
          ((n * R : ℕ) : ℝ) ^ 36 / 4 * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  obtain ⟨n₀, A, h8, hA, hbd⟩ := exists_wordSector_bounds (C := C) hσ
  obtain ⟨m, hm⟩ := exists_div_threshold A hε
  refine ⟨max n₀ m, ?_⟩
  intro Q _ T c' _ _ X X' _ _ n R d _ _ hn hR h hN hd v hv p hp K hK hKN z hz a' _ _ hgap q₀ f₀ hsel
    hphase B H E
  obtain ⟨F, _, _, _, J, L, Y, Φ, hY, hH, hJ, hHJ, hfl, hΦ, hD, -, -, W, hW, hc, hnear, hcompr,
    hfloor⟩ := hbd T c' X X' hn hR h ((le_max_left _ _).trans hN) v hv p hp K hK hKN z hz a' hgap q₀
      f₀ hsel hphase
  have hε' := hm _ ((le_max_right _ _).trans hN)
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := Selector.band_transfer (μ := ((n * R : ℕ) : ℝ) ^ 36 / 4)
    (a := ((n * R : ℕ) : ℝ) ^ 36 / 4) hH hHJ hJ hfl le_rfl hW hc (hnear.trans hε')
    (hcompr.trans hε') hfloor
  have e : ((J ∘L Φ) ∘L adjoint Y.subtypeL) ∘L Y.subtypeL = J ∘L Φ := by
    calc _ = (J ∘L Φ) ∘L (adjoint Y.subtypeL ∘L Y.subtypeL) := rfl
      _ = _ := by rw [adjoint_subtypeL_comp_subtypeL]; rfl
  obtain ⟨W', h₁, h₂, h₃, h₄⟩ := exists_linearIsometry_band hY
    (opNorm_le_one_of_adjoint_comp (sparseInsert_isometry (n := n) (d := d)
      (⟨0, by omega⟩ : Fin R)).1) k₁ k₂ (by rw [e]; exact k₃) k₄ k₅
  refine ⟨W', h₁, ?_, h₃, h₄⟩
  rw [hD]
  exact h₂

end CategoryTheory.Center
