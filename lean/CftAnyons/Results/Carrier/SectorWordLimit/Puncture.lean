/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.SectorWord
public import CftAnyons.Defs.TrialTest
public import CftAnyons.Results.Carrier.SectorClockLocal
public import CftAnyons.Results.Carrier.SectorClockForm
public import CftAnyons.Results.Carrier.SectorPlaceholder
public import CftAnyons.Results.Carrier.SectorWordLimit.Comparison
public import CftAnyons.Results.Carrier.SectorWordLimit.Instance
public import CftAnyons.Results.Carrier.SparseCode
public import CftAnyons.Results.Carrier.SparseProgram

/-!
# The word sectors at a listed puncture

At a puncture that one trial alone selects, the ring Hamiltonian on the word sectors is a clock
selector with a path chart for every trial, and its hypotheses are those of
`CftAnyons.Selector.exists_selector_program_bounds`. The coherent idle embedding of the chart, after
the insertion of the spin words at the offset `0`, is the idle comparison of the selected trial.

## Main results

* `CategoryTheory.Center.exists_wordSector_bounds`: heat, evolution and band on the word sectors,
  and how the word sectors sit in the ring.
-/

@[expose] public section

universe w v u

open CategoryTheory MonoidalCategory ExactPairing ContinuousLinearMap Module CftAnyons
  CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProduct InnerProductSpace TensorProduct

namespace CategoryTheory

section HomSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The square of the norm of a morphism space is the trace form. `db: hom-hilbert-space` -/
private theorem homSpace_norm_sq {a a' V : C} [ExactPairing a a'] (f : HomSpace a a' V) :
    ‖f‖ ^ 2 = (traceForm (X := a) (Y := V) a' f f).re :=
  (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm

/-- The test of the trials, read in the Hilbert spaces of the path charts.
`module: sector-word-limit.heat` -/
private theorem test_hypotheses {Q : Type*} {T : TrialObjects C Q} {z : Center C} {a' : C}
    [ExactPairing z.1 a'] {c' : Q → C} [∀ q, ExactPairing (T.probe q) (c' q)] {σ : ℝ}
    {i₀ j₀ : ∀ q, HomSpace z.1 a' (T.mark q) →ₗᵢ[ℂ] HomSpace z.1 a' (T.swept q ⊗ T.probe q)}
    (hi : ∀ q f, i₀ q f = T.start z q f) (hj : ∀ q g, j₀ q g = T.back z c' q g)
    (hgap : T.HasGap z a' c' σ) {q₀ : Q} {f₀ : z.1 ⟶ T.mark q₀} (hsel : T.Selects z a' c' q₀ f₀) :
    (∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2) ∧
    ‖(show HomSpace z.1 a' (T.mark q₀) from f₀)‖ = 1 ∧
    (∃ g₀, j₀ q₀ g₀ = i₀ q₀ f₀) ∧
    (∀ f g, i₀ q₀ f = j₀ q₀ g → ∃ a : ℂ, f = a • (show HomSpace z.1 a' (T.mark q₀) from f₀)) ∧
    ∀ q, q ≠ q₀ → ∀ f g, i₀ q f = j₀ q g → f = 0 := by
  refine ⟨fun q f g ↦ ?_, ?_, ?_, fun f g e ↦ ?_, fun q hq f g e ↦ ?_⟩
  · obtain ⟨f', g', h₁, h₂⟩ := hgap q f g
    refine ⟨f', g', (hi q f').trans (h₁.trans (hj q g').symm), ?_⟩
    rw [homSpace_norm_sq, homSpace_norm_sq, homSpace_norm_sq, hi, hj]
    exact h₂
  · have e : ‖(show HomSpace z.1 a' (T.mark q₀) from f₀)‖ ^ 2 = 1 :=
      (homSpace_norm_sq _).trans ((congrArg Complex.re hsel.norm).trans Complex.one_re)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e
  · obtain ⟨g₀, hg₀⟩ := hsel.solution
    exact ⟨g₀, (hj q₀ g₀).trans (hg₀.trans (hi q₀ f₀).symm)⟩
  · exact hsel.line f g ((hi q₀ f).symm.trans (e.trans (hj q₀ g)))
  · exact hsel.empty q hq f g ((hi q f).symm.trans (e.trans (hj q g)))

end HomSpace

/-- The projection to a subspace, written with an equal subspace. -/
private theorem subtypeL_comp_adjoint_of_eq {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {A B : Submodule ℂ S} (h : A = B) :
    A.subtypeL ∘L adjoint A.subtypeL = B.subtypeL ∘L B.orthogonalProjectionOnto := by
  subst h
  rw [Submodule.adjoint_subtypeL]

/-- A map that keeps the norms has norm at most one. -/
private theorem opNorm_le_one_of_norm_eq {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {A : F →L[ℂ] G} (h : ∀ x, ‖A x‖ = ‖x‖) : ‖A‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, h]

/-- The branch spaces meet in the sparse code. -/
private theorem iInf_sparsePrefixSpace {n R d : ℕ} (hn : 2 ≤ n) (hR : 2 ≤ R) :
    ⨅ k : Fin (n * R - 1), sparsePrefixSpace n R (Fin d) (k + 2) =
      sparsePrefixSpace n R (Fin d) (n * R) :=
  (sparsePrefixSpace_spec n R (Fin d) (by omega)).2.2.1 (by nlinarith)

/-- The floor off the range of a map, with the smaller constant of the band. -/
private theorem floor_off_range {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    {J : F →L[ℂ] G} {H : G →L[ℂ] G} {V : Submodule ℂ G} {N : ℝ} (hN : 8 ≤ N)
    (hV : LinearMap.range J.toLinearMap = V)
    (h : ∀ x ∈ Vᗮ, (N ^ 2) ^ 54 / 2 * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re) (r : G) (hr : adjoint J r = 0) :
    N ^ 36 / 4 * ‖r‖ ^ 2 ≤ (⟪r, H r⟫_ℂ).re := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (h r ?_)
  · have h₁ : N ^ 36 ≤ (N ^ 2) ^ 54 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₂ : 0 ≤ N ^ 36 := by positivity
    linarith
  · rw [← hV, Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    exact (adjoint_inner_right J x r).symm.trans (by rw [hr, inner_zero_right])

namespace Center

/-- The ring at a listed puncture. An isometry `J` from a Hilbert space `F`, the sum of the word
sectors, intertwines the Hamiltonian with an operator `L`, and off the range of `J` the Hamiltonian
is at least `N ^ 36 / 4`. The idle comparison is `J Φ P E₀` with a contraction `Φ` on the sparse
code. The heat, the evolution and the band of `L` are those of the program operator of `K q₀` up to
errors of order `1 / N`. The numbers `n₀` and `A` depend on the constant `σ` of the test only.
`module: sector-word-limit.heat` -/
theorem exists_wordSector_bounds {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {σ : ℝ} (hσ : 0 < σ) :
    ∃ (n₀ : ℕ) (A : ℝ), 8 ≤ n₀ ∧ 0 ≤ A ∧ ∀ {Q : Type w} [Fintype Q] (T : TrialObjects C Q)
      (c' : Q → C) [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : n₀ ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a'),
      let N : ℝ := (n * R : ℕ)
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let D := sectorComparison z a' X v (by omega) p q₀ f₀
      let B := programOnData (show 0 < R by omega) (K q₀)
      let S := EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))
      ∃ (F : Type (max v w)) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
        (_ : FiniteDimensional ℂ F) (J : F →L[ℂ] RingSpace z a' X (n * R)) (L : F →L[ℂ] F)
        (Y : Submodule ℂ S) (Φ : Y →L[ℂ] F),
        Y = sparsePrefixSpace n R (Fin d) (n * R) ∧ IsSelfAdjoint H ∧ adjoint J ∘L J = 1 ∧
        H ∘L J = J ∘L L ∧
        (∀ r, adjoint J r = 0 → N ^ 36 / 4 * ‖r‖ ^ 2 ≤ (⟪r, H r⟫_ℂ).re) ∧ ‖Φ‖ ≤ 1 ∧
        D = J ∘L (Φ ∘L adjoint Y.subtypeL) ∘L sparseInsert n R d ⟨0, by omega⟩ ∧
        (∀ {t r τ : ℝ}, 0 < t → 8 / t ≤ N → A ≤ N →
          -r • (Y.subtypeL ∘L adjoint Y.subtypeL) ≤ B →
          (finrank ℂ F : ℝ) ≤ Real.exp (N ^ 2) →
          (LinearMap.trace ℂ S (NormedSpace.exp (-(t / 2) • B) : S →L[ℂ] S)).re -
            ((finrank ℂ S : ℝ) - finrank ℂ Y) ≤ τ → 0 ≤ τ →
          traceNorm (NormedSpace.exp (-t • L) - (Φ ∘L adjoint Y.subtypeL) ∘L
            NormedSpace.exp (-t • B) ∘L adjoint (Φ ∘L adjoint Y.subtypeL)) ≤
            (1 + A * (t * Real.exp (t * (r / 2 + 1)) + 2 * Real.exp (t * r / 2)) * τ) / N) ∧
        (∀ t : ℝ, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • L) ∘L (Φ ∘L adjoint Y.subtypeL) -
          (Φ ∘L adjoint Y.subtypeL) ∘L NormedSpace.exp (((t : ℂ) * Complex.I) • B)‖ ≤
            A * (2 + |t|) / N) ∧
        ∃ W : Y →L[ℂ] F, adjoint W ∘L W = 1 ∧ Commute L (W ∘L adjoint W) ∧ ‖W - Φ‖ ≤ A / N ∧
          ‖adjoint W ∘L L ∘L W - adjoint Y.subtypeL ∘L B ∘L Y.subtypeL‖ ≤ A / N ∧
          ∀ x ∈ W.rangeᗮ, N ^ 36 / 4 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_ℂ := by
  classical
  obtain ⟨n₀, A, hbd⟩ := Selector.exists_selector_program_bounds hσ
  refine ⟨n₀, A, hbd.1, hbd.2.1, ?_⟩
  intro Q _ T c' _ _ X X' _ _ n R d _ _ hn hR h hN v hv p hp K hK hKN z hz a' _ _ hgap q₀ f₀ hsel
    hphase
  have hR0 : 0 < R := by omega
  have hN8 : (8 : ℝ) ≤ (n * R : ℕ) := Nat.ofNat_le_cast.2 (hbd.1.trans hN)
  -- the program operators
  let B' (q : Q) := programOnData hR0 (K q)
  have hBsa (q) : IsSelfAdjoint (B' q) := (programOnData_energy hR0 (hK q)).1
  have hBN (q) : ‖B' q‖ ≤ (n * R : ℕ) := (programOnData_energy hR0 (hK q)).2.2.2.2.1 (hKN q).le
  have hBX (q) (x) (_ : x ∈ sparsePrefixSpace n R (Fin d) (n * R)) :
      B' q x ∈ sparsePrefixSpace n R (Fin d) (n * R) := by
    rw [← DFunLike.congr_fun (programOnData_energy hR0 (hK q)).2.1 x]
    exact Submodule.coe_mem _
  -- the word sectors and the chart
  have hform := sectorHamiltonian_comp_wordSectorMap z hz a' X X' hv h p B'
  have hbounds := sectorHop_sectorProgram_bounds z hz a' X X' hv h hBsa
  have hunused := sectorHamiltonian_unused z hz a' X X' hv h hp hBsa
  have hJP := subtypeL_comp_adjoint_of_eq (iInf_sparsePrefixSpace (d := d) hn hR)
  have hBP := programOnData_energy hR0 (hK q₀)
  obtain ⟨i₀, j₀, c, hc⟩ :=
    exists_sectorPathChart z hz a' X X' c' hn hR h hv B' hBX
  have htest := test_hypotheses hc.1 hc.2.1 hgap hsel
  -- the phase at the seam
  have hpN : p q₀ ^ (n * R) ≠ 0 := pow_ne_zero _ fun e ↦ by simpa [e] using hp q₀
  have htw : inverseTwist z a' ≫ f₀ = p q₀ ^ (n * R) • f₀ := by
    rw [← hphase, Linear.smul_comp, Category.id_comp]
  have key := hbd.2.2 (F := fun w ↦ wordSector z a' X v w) (rowSource z a' X X' v h)
    (rowTarget z a' X X' v h) hN i₀ j₀ (fun k ↦ sparsePrefixSpace n R (Fin d) (k + 2)) c htest.1 q₀
    (f₀ : HomSpace z.1 a' (T.mark q₀)) htest.2.2.1.choose htest.2.1 htest.2.2.1.choose_spec
    htest.2.2.2.1 htest.2.2.2.2 p hp (sectorHop z a' X X' v h) hbounds.1 (p q₀ ^ (n * R))⁻¹
    (mul_inv_cancel₀ hpN) (fun e j he x ↦ hc.2.2.2.1 q₀ e j he f₀ _ hpN htw x)
    (sectorProgram z a' X X' v h B') hbounds.2.1 (B' q₀) (hc.2.2.2.2.1 q₀) (hc.2.2.2.2.2 q₀)
    (hbounds.2.2 hBN) (by rw [hJP]; exact hBP.2.1) (by rw [hJP]; exact hBP.2.2.1)
  exact ⟨PiLp 2 fun w ↦ wordSector z a' X v w, inferInstance, inferInstance, inferInstance,
    wordSectorMap z a' X v, _, _, _, iInf_sparsePrefixSpace hn hR, hunused.1, hform.1, hform.2.2,
    floor_off_range hN8 hform.2.1 (hunused.2.2.2 hBN),
    opNorm_le_one_of_norm_eq ((c q₀).norm_idleEmbedding _ htest.2.1 (hp q₀) (by omega)),
    sectorComparison_eq hn hR z a' X (c q₀) (hc.2.2.1 q₀) p f₀, key.1, key.2.1, key.2.2⟩

end Center

end CategoryTheory
