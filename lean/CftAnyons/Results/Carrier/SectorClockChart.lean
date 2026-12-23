/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockPathChart
public import CftAnyons.Results.Carrier.ProbeSeam
public import CftAnyons.Results.Carrier.SectorClockChart.BranchWords
public import CftAnyons.Results.Carrier.SectorClockChart.IdleWords
public import CftAnyons.Results.Carrier.SectorClockChart.ProbeMoves
public import CftAnyons.Results.Carrier.SectorClockChart.Program
public import CftAnyons.Results.Carrier.SectorClockChart.Rows
public import CftAnyons.Results.Carrier.SparseCode

/-!
# The path chart of a charged mark at any puncture

Module `sector-clock-chart`. The legal clock words with one mark of the trial `q` are the vertices
of the clock path of that mark. Read from the mark, their sectors are the coefficient space of the
charge tensor the data space, and in these coordinates every row of the ring selector along the path
is a difference. The start and the end of the sweep are the start and the return map of the trial.

## Main results

* `CategoryTheory.Center.exists_sectorPathChart`: the chart, the idle states, the hop with the
  inverse twist at the seam, and the program.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct InnerProductSpace

/-- The start map and the return map are isometries of the trace forms. -/
private theorem exists_start_back {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {Q : Type*}
    (T : TrialObjects C Q) (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (c' : Q → C) [∀ q, ExactPairing (T.probe q) (c' q)]
    [∀ q, IsStandard (T.probe q) (c' q)] (q : Q) :
    ∃ i₀ j₀ : HomSpace z.1 a' (T.mark q) →ₗᵢ[ℂ] HomSpace z.1 a' (T.swept q ⊗ T.probe q),
      (∀ f, i₀ f = T.start z q f) ∧ ∀ g, j₀ g = T.back z c' q g := by
  have key (L : (z.1 ⟶ T.mark q) →ₗ[ℂ] (z.1 ⟶ T.swept q ⊗ T.probe q))
      (hL : ∀ f, traceForm a' (L f) (L f) = traceForm a' f f) :
      ∃ i : HomSpace z.1 a' (T.mark q) →ₗᵢ[ℂ] HomSpace z.1 a' (T.swept q ⊗ T.probe q),
        ∀ f, i f = L f := by
    let L' : HomSpace z.1 a' (T.mark q) →ₗ[ℂ] HomSpace z.1 a' (T.swept q ⊗ T.probe q) := L
    refine ⟨⟨L', fun f ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩, fun _ ↦ rfl⟩
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg Complex.re (hL f)
  obtain ⟨i₀, hi⟩ := key (T.start z q) fun f ↦
    (traceForm_comp_isometry_and_bend z hz a' (c' := c' q) f f).1 _ (T.after_isometry q)
  obtain ⟨j₀, hj⟩ := key (T.back z c' q) fun f ↦
    (traceForm_comp_isometry_and_bend z hz a' (c' := c' q) f f).2 _ (T.before_isometry q)
  exact ⟨i₀, j₀, hi, hj⟩

/-- A sparse prefix space is spanned by the words in it. -/
private theorem sparsePrefixSpace_le_span {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) : sparsePrefixSpace n R V k ≤ Submodule.span ℂ {y | y ∈ sparsePrefixSpace n R V k ∧
      ∃ b : Fin (n * R) → Option V, y = EuclideanSpace.single b (1 : ℂ)} :=
  Submodule.span_mono fun _ ⟨w, hw, hs⟩ ↦ ⟨Submodule.subset_span ⟨w, hw, hs⟩, w, hw⟩

/-- The path chart of the mark of the trial `q` at any puncture.
`module: sector-clock-chart.chart` -/
theorem exists_sectorPathChart {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] [DecidableEq Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X'] (c' : Q → C)
    [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
    (hn : 2 ≤ n) (hR : 2 ≤ R) [Nonempty V] (h : 2 ≤ n * R)
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hK : ∀ q, ∀ x ∈ sparsePrefixSpace n R V (n * R), K q x ∈ sparsePrefixSpace n R V (n * R)) :
    let N := n * R
    let S := EuclideanSpace ℂ (Fin N → Option V)
    let δ : ℝ := ((N : ℝ) ^ 2)⁻¹
    let Y : Fin (N - 1) → Submodule ℂ S := fun k ↦ sparsePrefixSpace n R V (k + 2)
    ∃ (i₀ : ∀ q, HomSpace z.1 a' (T.mark q) →ₗᵢ[ℂ] HomSpace z.1 a' (T.swept q ⊗ T.probe q))
      (j₀ : ∀ q, HomSpace z.1 a' (T.mark q) →ₗᵢ[ℂ] HomSpace z.1 a' (T.swept q ⊗ T.probe q))
      (c : ∀ q, ClockPathChart (F := fun w ↦ wordSector z a' X v w) δ (rowSource z a' X X' v h)
        (rowTarget z a' X X' v h) q
        (HomSpace z.1 a' (T.mark q)) (HomSpace z.1 a' (T.swept q ⊗ T.probe q))
        (HomSpace z.1 a' (T.mark q)) S (i₀ q) (j₀ q) (N - 1) le_rfl Y),
      -- the two comparison maps
      (∀ q f, i₀ q f = T.start z q f) ∧ (∀ q g, j₀ q g = T.back z c' q g) ∧
      -- the idle coordinates of the sparse words
      (∀ q (j : Fin N) (f : z.1 ⟶ T.mark q) (d : Fin N → Option V),
        EuclideanSpace.single d (1 : ℂ) ∈ sparsePrefixSpace n R V N →
        (((c q).idle j).symm ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ]
          EuclideanSpace.single d (1 : ℂ)) :
          RingSpace z a' X N) = f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ d j, trivial⟩⟩)
            (fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩) N j id) ∧
      -- the idle hop, across the seam with the inverse of the inverse twist
      (∀ q (e : HopEdge Q N) (j : Fin N), e.src = clockPathWord q j .idle →
        ∀ (f : z.1 ⟶ T.mark q) (τ : ℂ), τ ≠ 0 → inverseTwist z a' ≫ f = τ • f →
        ∀ x : ↥(⨅ k, Y k),
        (blockOp (F := fun w ↦ wordSector z a' X v w) e.src e.tgt (sectorHop z a' X X' v h e)
          (PiLp.single 2 (clockPathWord q j .idle)
            (((c q).idle j).symm ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] (x : S)))) :
            PiLp 2 fun w ↦ wordSector z a' X v w)
            (clockPathWord q (finRotate N j) .idle) =
          ((c q).idle (finRotate N j)).symm ((if (j : ℕ) + 1 = N then τ⁻¹ else 1 : ℂ) •
            ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] (x : S)))) ∧
      -- the program: at the final head it is `K q`, on all other path words it is zero
      (∀ q (j : Fin N) (k : Fin (N - 1)), (k : ℕ) + 2 = N →
        ∀ x : wordSector z a' X v (clockPathWord q j (.branch (Fin.castLE le_rfl k))),
        (((c q).branch j k (sectorProgram z a' X X' v h K _ x)) :
            HomSpace z.1 a' (T.mark q) ⊗[ℂ] S) =
          ((clockNorm N / δ ^ 2 : ℝ) : ℂ) • (K q).toLinearMap.lTensor (HomSpace z.1 a' (T.mark q))
            ((c q).branch j k x : HomSpace z.1 a' (T.mark q) ⊗[ℂ] S)) ∧
      ∀ q (j : Fin N) (u : ClockStep N), (∀ k : Fin (N - 1), (k : ℕ) + 2 = N → u ≠ .branch k) →
        sectorProgram z a' X X' v h K (clockPathWord q j u) = 0 := by
  intro N S δ Y
  have h4 : 4 ≤ n * R := Nat.mul_le_mul hn hR
  have : NeZero (n * R) := ⟨by omega⟩
  have hN : n * R - 1 + 1 = n * R := by omega
  obtain ⟨hanti, -, hinf, -⟩ := sparsePrefixSpace_spec n R V (by omega)
  obtain ⟨Sh, hSh, hcode, hShY⟩ := exists_dataRotation (V := V) hn hR
  have hSY (k : ℕ) (hk : k ≤ n * R) (i : ℕ) (y) :
      (Sh ^ i) y ∈ sparsePrefixSpace n R V k ↔ y ∈ sparsePrefixSpace n R V k :=
    hShY _ (hanti hk) i y
  choose i₀ j₀ hi₀ hj₀ using exists_start_back T z hz a' c'
  choose ΘI hI using fun q j ↦ exists_idle_coordinates z hz a' X X' hv q j (Sh ^ (j : ℕ))
  choose ΘD hD using fun q j ↦ exists_done_coordinates z hz a' X X' hv q j (Sh ^ (j : ℕ))
  choose ΘS hS using fun q j y ↦
    exists_sweep_coordinates z hz a' X X' hv hN y q j (Sh ^ (j : ℕ))
  choose ω hω hcollect hextend hprogram using exists_branchWords z hz a' X X' hv h
  choose ΘB hB using fun q j k ↦ hω q j k (Sh ^ (j : ℕ)) (hSY _ (by omega) _)
  have hidle (q : Q) (j : Fin (n * R)) (f : z.1 ⟶ T.mark q) (d : Fin (n * R) → Option V)
      (hd : EuclideanSpace.single d (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R)) :
      ((ΘI q j).symm ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] EuclideanSpace.single d (1 : ℂ)) :
        RingSpace z a' X (n * R)) = f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ d j, trivial⟩⟩)
          (fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩) (n * R) j id := by
    have key := hI q j (fun i ↦ d ((finRotate (n * R) ^ (j : ℕ)) i)) f
    rw [(hcode j d hd).2] at key
    exact key.trans (ringRotation_pow_idleWord z hz X X' q j d f)
  let ΘB' (q : Q) (j : Fin (n * R)) (k : Fin (n * R - 1)) :=
    (Submodule.subtypeₗᵢ _).comp (ΘB q j k).toLinearIsometry
  refine ⟨i₀, j₀, fun q ↦
    { length := .inr rfl
      antitone := fun k k' hk ↦ hanti (by simpa using hk)
      idle := ΘI q
      sweep := ΘS q
      done := ΘD q
      branch := ΘB q
      absent := fun j k hm ↦ absurd hm (by omega)
      row_start := ?_
      row_sweep := ?_
      row_done := ?_
      row_branch := ?_
      row_extend := ?_
      row_absent := fun j k hm ↦ absurd hm (by omega) }, hi₀, hj₀, hidle, ?_, ?_, ?_⟩
  · intro j y hy e hs ht x
    obtain ⟨hk, hr, hw⟩ := e.kind_of_idle_sweep (by omega) δ q j hy hs ht
    have := norm_moveRow_probe z hz a' X X' hv h δ e q j _ hs ht _ hk _ hr (.inl rfl) _ _ _ _
      (hI q j) (hS q j y) (i₀ q)
      (fun b m ↦ (arcOp_emit_idleWord z X X' hv hN h q y hy b m).trans
        (congrArg (· ≫ _) (hi₀ q m).symm)) x
    rwa [hw] at this
  · intro j y y' hy e hs ht x
    obtain ⟨hk, hr, hw⟩ := e.kind_of_sweep_sweep (by omega) δ q j hy hs ht
    have := norm_moveRow_probe z hz a' X X' hv h δ e q j _ hs ht _ hk _ hr (.inr (.inl rfl)) _ _ _ _
      (hS q j y) (hS q j y') LinearIsometry.id
      (fun b m ↦ arcOp_carry_sweepWord z X X' hv hN h q y y' hy b m) x
    simpa [hw] using this
  · intro j y hy e hs ht x
    obtain ⟨hk, hr, hw⟩ := e.kind_of_done_sweep (by omega) δ q j hy hs ht
    have := norm_moveRow_probe z hz a' X X' hv h δ e q j _ hs ht _ hk _ hr (.inr (.inr rfl)) _ _ _ _
      (hD q j) (hS q j y) (j₀ q)
      (fun b m ↦ (arcOp_absorb_doneWord z X X' hv hz a' c' hN h q y hy b m).trans
        (congrArg (· ≫ _) (hj₀ q m).symm)) x
    simpa [hw] using this
  · intro j k hk0 e hs ht x
    obtain ⟨hk, hr, hw⟩ := e.kind_of_idle_branch (by omega) δ q j (k := k) hk0 hs ht
    have := norm_moveRow_collect z hz a' X X' hv h δ e q j (Sh ^ (j : ℕ)) hs ht _ hk _ hr
      (.inl ⟨h, rfl⟩) _ (ω q k) (sparsePrefixSpace n R V (k + 2)) (sparsePrefixSpace_le_span _)
      (hSY _ (by omega) _) (ΘI q j).toLinearIsometry (ΘB' q j k) (fun x ↦ (ΘB q j k x).2)
      (fun b _ m ↦ ⟨_, hI q j b m, (ΘI q j).apply_symm_apply _⟩) (hB q j k)
      (hcollect q k hk0) x
    rwa [hw] at this
  · intro j k k' hk0 e hs ht x
    obtain ⟨hk, hr, hw⟩ := e.kind_of_branch_branch (by omega) δ q j (k := k) (k' := k') hk0 hs ht
    have := norm_moveRow_collect z hz a' X X' hv h δ e q j (Sh ^ (j : ℕ)) hs ht _ hk _ hr
      (.inr ⟨_, _, _, rfl⟩) (ω q k) (ω q k') (sparsePrefixSpace n R V (k' + 2))
      (sparsePrefixSpace_le_span _) (hSY _ (by omega) _) (ΘB' q j k) (ΘB' q j k')
      (fun x ↦ (ΘB q j k' x).2) (fun b hb ↦ hB q j k b (hanti (by omega) hb)) (hB q j k')
      (hextend q k k' hk0) x
    rwa [hw, Complex.ofReal_one, one_smul] at this
  · intro q e j he f τ hτ hf x
    exact sectorHop_idle z hz a' X X' hv h q (ΘI q) (hidle q) e j he f τ hτ hf x
      ((hinf h).le x.2)
  · intro q j k hk x
    have hk' : (k : ℕ) + 2 = n * R := hk
    have key : Y k = sparsePrefixSpace n R V (n * R) := congrArg (sparsePrefixSpace n R V) hk'
    refine sectorProgram_final z hz a' X X' hv hn hR h K q (hK q) j k hk (Sh ^ (j : ℕ)) (hSh j)
      (hSY _ le_rfl j) (ω q k) (hprogram q K k hk) (ΘB' q j k) (fun x ↦ ?_)
      (fun b hb ↦ hB q j k b (key.ge hb)) x
    rw [← key]
    exact (ΘB q j k x).2
  · exact fun q j u hu ↦ sectorProgram_eq_zero z hz a' X X' hv h K q j u hu

end CategoryTheory.Center
