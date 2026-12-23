/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorModel
public import CftAnyons.Defs.TwistMatching
public import CftAnyons.Defs.ExtendedTraceNorm
import CftAnyons.Defs.TraceNormTransport
import CftAnyons.ForMathlib.ExponentialShift
import CftAnyons.ForMathlib.PartialIsometryCode
import CftAnyons.Results.Carrier.ProbeTrials
import CftAnyons.Results.Carrier.RingDimensionBound
import CftAnyons.Results.Carrier.SectorLowerBound
import CftAnyons.Results.Carrier.SectorSpinHeat
import CftAnyons.Results.Carrier.SectorWordLimit
import CftAnyons.Results.Fusion.ChargedGroupCode
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.RingOfBlocks
import CftAnyons.Results.Fusion.SectorSiteCode

/-!
# Heat, real times and rotation on the comparison maps of the sectors

Module `sector-ring-heat`. The site Hamiltonian of a schedule for finitely many sectors is one
sequence of elements of the stage algebras. Its blocks at all punctures are almost nonnegative with
one bound. At a listed puncture `ζ s` the comparison maps `W.code spin k s ∘L (T s).T k` carry its
heat to the heat of the sector `s` in trace norm, its evolution to the evolution of the sector, and
the rotation by one group to the rotation of the sector through `1 / n`. The estimates are those of
the ring of blocks, carried over by the unitary regrouping.

## Main results

* `CategoryTheory.Center.sectorSite_lower`, `CategoryTheory.Center.sectorSite_bound`: the lower
  bound at every puncture and the bound of the heats in the stage algebra.
* `CategoryTheory.Center.sectorSite_heat`, `CategoryTheory.Center.sectorSite_evolution`: the limits
  of the heat and of the evolution at a listed puncture.
* `CategoryTheory.Center.sectorSite_rotation`: the rotation by one group.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap Filter Topology
open NormedSpace (exp)
open scoped InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-! ### The regrouping of the ring -/

/-- The regrouping of a ring of blocks to the ring of its sites is unitary. -/
private theorem regroup_unitary (z : Center C) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    (Y : C) (m N : ℕ) {M : ℕ} (e : N * m = M) :
    adjoint (siteRegroup z a' Y m N e) ∘L siteRegroup z a' Y m N e = 1 ∧
      siteRegroup z a' Y m N e ∘L adjoint (siteRegroup z a' Y m N e) = 1 := by
  subst e
  obtain ⟨W, hW⟩ := exists_blockPower_linearIsometryEquiv z a' Y m N
  have h : siteRegroup z a' Y m N rfl = (W : RingSpace z a' (tensorPow Y m) N →L[ℂ] _) := by
    ext1 f
    refine Eq.trans ?_ (hW f).symm
    change f ≫ (blockPowerIso Y m N).hom ≫ eqToHom _ = _
    rw [eqToHom_refl, Category.comp_id]
  rw [h]
  constructor <;> ext1 x <;> simp [LinearIsometryEquiv.adjoint_eq_symm]

private theorem eventually_mul_one_add_log_le (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * (1 + Real.log x) ≤ x := by
  have h := ((Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).add
    Real.isLittleO_log_id_atTop).const_mul_left K
  filter_upwards [h.bound one_pos, eventually_ge_atTop 0] with x hx h0
  rw [one_mul, id, Real.norm_of_nonneg h0] at hx
  exact (le_abs_self _).trans hx

/-- The logarithm of the dimension of the ring of `N` blocks of at most `L (1 + log N)` sites is at
most `N ^ 2` for large `N`. -/
private theorem eventually_log_finrank_le (z : Center C) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (Y : C) (L : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L * (1 + Real.log N) →
      Real.log (Module.finrank ℂ (RingSpace z a' (tensorPow Y m) N)) ≤ (N : ℝ) ^ 2 := by
  obtain ⟨a, ha⟩ := exists_finrank_hom_tensorPow_le z.1 Y
  let l := Real.log (a + 1 : ℕ)
  have hl : 0 ≤ l := Real.log_natCast_nonneg _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_mul_one_add_log_le (2 * l * L)), eventually_gt_atTop 0] with N hN hN0 m hm hmL
  obtain ⟨W, -⟩ := exists_blockPower_linearIsometryEquiv z a' Y m N
  rw [W.toLinearEquiv.finrank_eq]
  have hdim : Module.finrank ℂ (RingSpace z a' Y (N * m)) ≤ (a + 1) ^ (N * m + 1) :=
    (ha _).trans (Nat.pow_le_pow_left a.le_succ _)
  rcases (Module.finrank ℂ (RingSpace z a' Y (N * m))).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  have h1 : (1 : ℝ) ≤ N * m := by exact_mod_cast Nat.mul_pos hN0 hm
  calc Real.log (Module.finrank ℂ (RingSpace z a' Y (N * m)))
      ≤ Real.log ((a + 1 : ℕ) ^ (N * m + 1) : ℝ) :=
        Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hdim)
    _ = (N * m + 1) * l := by rw [Real.log_pow, Nat.cast_succ, Nat.cast_mul]
    _ ≤ (2 * (N * m)) * l := by gcongr; linarith
    _ = N * (2 * l * m) := by ring
    _ ≤ N * (2 * l * (L * (1 + Real.log N))) := by gcongr
    _ ≤ N * N := by gcongr; linarith
    _ = (N : ℝ) ^ 2 := (sq _).symm

/-! ### The numbers of a tower with sectors -/

section Numbers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}

private theorem add_two_le_n (F : FiniteSpinTower A Rot X₀) (hn : 2 ≤ F.n 0) (k : ℕ) :
    k + 2 ≤ F.n k := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [F.n_succ]; omega

/-- The energies of the spins of a sector are self-adjoint with norm at most the complementary
energy of the tower. -/
private theorem energy_facts {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)}
    {X : K →L[ℂ] K} {spin : ℝ} (T : SectorSpins F π U X spin) (k : ℕ) :
    IsSelfAdjoint (T.E k) ∧ ‖T.E k‖ ≤ F.c k ∧ -(0 : ℝ) • 1 ≤ T.E k := by
  have hc : 0 ≤ F.c k := by
    obtain ⟨w⟩ : Nonempty (ZMod (F.n k) → Fin (F.d k)) := ⟨fun _ ↦ ⟨0, F.d_pos k⟩⟩
    have h := (nonneg_iff_isPositive.1 ((T.E_nonneg k).trans (T.E_le k))).re_inner_nonneg_right
      (EuclideanSpace.single w (1 : ℂ))
    rw [smul_apply, one_apply_eq_self, inner_smul_right, EuclideanSpace.inner_single_left] at h
    simpa using h
  refine ⟨.of_nonneg (T.E_nonneg k), ?_, ?_⟩
  · refine (CStarAlgebra.norm_le_iff_le_algebraMap _ hc (T.E_nonneg k)).2
      ((T.E_le k).trans_eq ?_)
    ext1 x
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (F.c k) x).symm
  · refine Eq.trans_le ?_ (T.E_nonneg k)
    ext x
    simp

private theorem norm_markPhase (x : ℝ) (N : ℕ) : ‖markPhase x N‖ = 1 := by
  rw [markPhase, ← Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * (x / N)))]
  push_cast
  rfl

end Numbers

/-! ### The trials of the probe -/

section Probe

variable {ι : Type*} {ζ : ι → Puncture C} (P : SectorProbe ζ)

/-- The pairing of the probe object, for every trial. -/
@[reducible] private def probePairing (q : ι) : ExactPairing (P.trials.probe q) P.c' := P.pairing

attribute [local instance] probePairing

private theorem probe_isStandard (q : ι) : IsStandard (P.trials.probe q) P.c' := P.standard

private theorem trials_hasGap (p : Puncture C) :
    P.trials.HasGap p.obj.obj p.dual (fun _ ↦ P.c') 1 :=
  letI := P.pairing
  haveI := P.standard
  probeTrials_hasGap P.c P.c' P.isWeighted P.isometry p.obj.obj p.obj.property p.dual

private theorem trials_selects {spin : ι → ℝ} (hζ : IsTwistMatching ζ spin) (s : ι) :
    P.trials.Selects (ζ s).obj.obj (ζ s).dual (fun _ ↦ P.c') s (ζ s).unitVector :=
  letI := P.pairing
  haveI := P.standard
  probeTrials_selects P.c P.c' P.isWeighted P.isometry hζ s

/-- The idle letters are among the letters of the clock, so they are orthonormal with them.
Auxiliary to `module: sector-ring-heat.heat`. -/
theorem isObjectCopies_idleLetters {n R d : ℕ} {X : C}
    {v : ∀ a : SectorLetter ι n R (Fin d), P.trials.obj a.1 ⟶ X} (hv : IsObjectCopies v) :
    IsObjectCopies (idleLetters P v) := by
  let a : Option (Fin d) × Option ι → SectorLetter ι n R (Fin d)
    | (o, none) => ⟨.R, ⟨fun _ ↦ o, trivial⟩⟩
    | (o, some s) => ⟨.B0 s, ⟨fun _ ↦ o, trivial⟩⟩
  have hinj : Function.Injective a := by
    rintro ⟨o, _ | s⟩ ⟨o', _ | s'⟩ h
    · have h2 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
      exact congrArg (·, none) (congrFun h2 ⟨0, Nat.one_pos⟩)
    · exact nomatch (Sigma.mk.inj h).1
    · exact nomatch (Sigma.mk.inj h).1
    · obtain rfl : s = s' := ClockLetter.B0.inj (Sigma.mk.inj h).1
      have h2 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
      exact congrArg (·, some s) (congrFun h2 ⟨0, Nat.one_pos⟩)
  refine ⟨?_, ?_⟩
  · rintro ⟨o, _ | s⟩
    exacts [hv.1 (a (o, none)), hv.1 (a (o, some s))]
  · rintro ⟨o, _ | s⟩ ⟨o', _ | s'⟩ hne
    exacts [hv.2 (a (o, none)) (a (o', none)) (hinj.ne hne),
      hv.2 (a (o, none)) (a (o', some s')) (hinj.ne hne),
      hv.2 (a (o, some s)) (a (o', none)) (hinj.ne hne),
      hv.2 (a (o, some s)) (a (o', some s')) (hinj.ne hne)]

end Probe

/-! ### The outputs -/

private theorem zero_le_traceNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : E →L[ℂ] E) : 0 ≤ traceNorm S :=
  (Complex.nonneg_iff.1 (LinearMap.IsPositive.trace_nonneg
    (nonneg_iff_isPositive.1 (CFC.abs_nonneg S)).toLinearMap)).1

attribute [local instance] probePairing probe_isStandard

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)]
  [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
  {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {ζ : ι → Puncture C} {P : SectorProbe ζ}
  {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀}
  {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
  {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ} (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
  (W : SectorSchedule Y P F.n F.d F.c)

omit [Fintype ι] in
/-- The number of blocks of the rings tends to infinity. -/
private theorem tendsto_blocks (hn : 2 ≤ F.n 0) :
    Tendsto (fun k ↦ F.n k * W.R k) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
  have h1 := add_two_le_n F hn k
  exact (by omega : k ≤ F.n k).trans (Nat.le_mul_of_pos_right _ (two_pos.trans_le (W.two_le_R k)))

/-- The blocks of the site Hamiltonians at all punctures are at least `-ε` from one stage on.
`module: sector-ring-heat.lower` -/
theorem sectorSite_lower (hn : 2 ≤ F.n 0) {h : ∀ k, StageAlgebra C Y (W.size k)}
    (hh : ∀ k, IsSectorSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
      (Nat.mul_assoc _ _ _) (W.letters k) (fun s ↦ markPhase (spin s) (F.n k * W.R k))
      (fun s ↦ (T s).E k) (h k))
    (hsa : ∀ k, IsSelfAdjoint (h k)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ p : Puncture C,
    -ε • (1 : RingSpace p.obj.obj p.dual Y (W.size k) →L[ℂ] _) ≤
      stagePunctureProjection p Y _ (h k) := by
  let _ (k) := tensorPowExactPairing Y Y' (W.m k)
  have _ (k) : IsStandard (tensorPow Y (W.m k)) (dualPow Y' (W.m k)) :=
    isStandard_tensorPowExactPairing Y Y' (W.m k)
  obtain ⟨N₀, hN₀⟩ := exists_le_sectorHamiltonian (C := C) one_pos le_rfl hε
  filter_upwards [(tendsto_blocks W hn).eventually_ge_atTop N₀] with k hk p
  have : NeZero (F.d k) := ⟨(F.d_pos k).ne'⟩
  have hU := regroup_unitary p.obj.obj p.dual Y (W.m k) (F.n k * W.R k) (Nat.mul_assoc _ _ _)
  refine smul_one_le_of_intertwine hU.1 hU.2 (hh k p) ((hsa k).map _) fun x ↦ ?_
  have := hN₀ P.trials (fun _ ↦ P.c') (tensorPow Y (W.m k)) (dualPow Y' (W.m k))
    (by have := add_two_le_n F hn k; omega) (W.two_le_R k) (W.two_le k) hk (W.letters k)
    (W.isObjectCopies k) (fun s ↦ markPhase (spin s) (F.n k * W.R k)) (fun _ ↦ norm_markPhase _ _)
    (fun s ↦ (T s).E k) (fun s ↦ (energy_facts (T s) k).1)
    (fun s ↦ (energy_facts (T s) k).2.1.trans_lt (W.energy_lt k))
    (fun s ↦ (energy_facts (T s) k).2.2) p.obj.obj p.obj.property p.dual (trials_hasGap P p) x
  rwa [zero_add] at this

/-- The heats of the site Hamiltonians are bounded in the stage algebras, uniformly in the stage.
`module: sector-ring-heat.bound` -/
theorem sectorSite_bound (hn : 2 ≤ F.n 0) {h : ∀ k, StageAlgebra C Y (W.size k)}
    (hh : ∀ k, IsSectorSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
      (Nat.mul_assoc _ _ _) (W.letters k) (fun s ↦ markPhase (spin s) (F.n k * W.R k))
      (fun s ↦ (T s).E k) (h k))
    (hsa : ∀ k, IsSelfAdjoint (h k)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ c : ℝ, ∀ k, ‖exp ((-t : ℂ) • h k)‖ ≤ c := by
  obtain ⟨N₀, hN₀⟩ := exists_norm_exp_sectorSiteHamiltonian_le (C := C) one_pos le_rfl one_pos
  have hev : ∀ᶠ k in atTop, ‖exp ((-t : ℂ) • h k)‖ ≤ Real.exp (t * (0 + 1)) := by
    filter_upwards [(tendsto_blocks W hn).eventually_ge_atTop N₀] with k hk
    have : NeZero (F.d k) := ⟨(F.d_pos k).ne'⟩
    exact hN₀ P.trials (fun _ ↦ P.c') Y Y' (by have := add_two_le_n F hn k; omega)
      (two_pos.trans_le (W.two_le_R k)) (W.two_le_R k) (W.two_le k) (Nat.mul_assoc _ _ _) hk
      (W.letters k) (W.isObjectCopies k) _ (fun _ ↦ norm_markPhase _ _) (fun s ↦ (T s).E k)
      (fun s ↦ (energy_facts (T s) k).2.1.trans_lt (W.energy_lt k))
      (fun s ↦ (energy_facts (T s) k).2.2) (trials_hasGap P) (h k) (hsa k) (hh k) t ht
  obtain ⟨c, hc⟩ := (isBoundedUnder_of_eventually_le hev).bddAbove_range
  exact ⟨c, fun k ↦ hc ⟨k, rfl⟩⟩

/-- The heat of the ring at the puncture `ζ s` converges in trace norm to the heat of the sector
`s`, carried by the comparison maps `W.code spin k s ∘L (T s).T k`.
`module: sector-ring-heat.heat` -/
theorem sectorSite_heat (hn : 2 ≤ F.n 0) {h : ∀ k, StageAlgebra C Y (W.size k)}
    (hh : ∀ k, IsSectorSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
      (Nat.mul_assoc _ _ _) (W.letters k) (fun s ↦ markPhase (spin s) (F.n k * W.R k))
      (fun s ↦ (T s).E k) (h k))
    (hζ : IsTwistMatching ζ spin) (s : ι) (hX : ∀ t : ℝ, 0 < t → extendedTraceNorm (X s ^ t) ≠ ⊤)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ extendedTraceNorm
      (exp ((-t : ℂ) • stagePunctureProjection (ζ s) Y _ (h k)) -
        (W.code spin k s ∘L (T s).T k) ∘L (X s ^ t) ∘L adjoint (W.code spin k s ∘L (T s).T k)))
      atTop (𝓝 0) := by
  let _ (k) := tensorPowExactPairing Y Y' (W.m k)
  have _ (k) : IsStandard (tensorPow Y (W.m k)) (dualPow Y' (W.m k)) :=
    isStandard_tensorPowExactPairing Y Y' (W.m k)
  have hR (k) : 0 < W.R k := two_pos.trans_le (W.two_le_R k)
  obtain ⟨M, hM⟩ := (T s).exists_trace_exp_le (half_pos ht) (hX _ (half_pos ht))
  have hg : Tendsto (fun k ↦ traceNorm (exp (-t • stagePunctureProjection (ζ s) Y _ (h k)) -
      W.code spin k s ∘L exp (-t • (T s).E k) ∘L adjoint (W.code spin k s))) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun k ↦ ha.trans_le (zero_le_traceNorm _),
      fun ε hε ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := exists_traceNorm_exp_sectorHamiltonian_sub_le (C := C) (c₀ := 0) (Mtr := M)
      one_pos ht (half_pos hε)
    filter_upwards [(tendsto_blocks W hn).eventually_ge_atTop N₀, (tendsto_blocks W hn).eventually
      (eventually_log_finrank_le (ζ s).obj.obj (ζ s).dual Y W.logBound)] with k hk hlog
    have : NeZero (F.d k) := ⟨(F.d_pos k).ne'⟩
    have hle := hN₀ P.trials (fun _ ↦ P.c') (tensorPow Y (W.m k)) (dualPow Y' (W.m k))
      (by have := add_two_le_n F hn k; omega) (W.two_le_R k) (W.two_le k) hk (W.card_le k)
      (W.letters k) (W.isObjectCopies k) (fun r ↦ markPhase (spin r) (F.n k * W.R k))
      (fun _ ↦ norm_markPhase _ _) (fun r ↦ (T r).E k) (fun r ↦ (energy_facts (T r) k).1)
      (fun r ↦ (energy_facts (T r) k).2.1.trans_lt (W.energy_lt k)) (ζ s).obj.obj
      (ζ s).obj.property (ζ s).dual (trials_hasGap P (ζ s)) s (ζ s).unitVector
      (trials_selects P hζ s) (markPhase_pow_smul_id hζ s (two_pos.trans_le (W.two_le k)))
      (hlog _ (W.m_pos k) (W.m_le k)) (energy_facts (T s) k).2.2 (hM k)
    have hU := regroup_unitary (ζ s).obj.obj (ζ s).dual Y (W.m k) (F.n k * W.R k)
      (Nat.mul_assoc _ _ _)
    have htr := traceNorm_transport hU.1 hU.2 (hh k (ζ s))
      (sectorComparison (T := P.trials) (ζ s).obj.obj (ζ s).dual (tensorPow Y (W.m k))
        (W.letters k) (hR k) (fun r ↦ markPhase (spin r) (F.n k * W.R k)) s (ζ s).unitVector)
      (exp (-t • (T s).E k)) t
    rw [← chargedSiteCode_idleLetters] at htr
    exact (htr.trans_le hle).trans_lt (half_lt_self hε)
  have := (T s).tendsto_heat (fun k ↦ W.code spin k s) (fun k ↦ chargedSiteCode_isometry hζ
    (isObjectCopies_idleLetters P (W.isObjectCopies k)) (hR k) s) _ ht hg
  refine this.congr fun k ↦ ?_
  rw [exp_real_smul]

/-- Real times: on the comparison maps the ring at the puncture `ζ s` evolves as the sector `s`,
uniformly on bounded times. `module: sector-ring-heat.evolution` -/
theorem sectorSite_evolution (hn : 2 ≤ F.n 0) {h : ∀ k, StageAlgebra C Y (W.size k)}
    (hh : ∀ k, IsSectorSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
      (Nat.mul_assoc _ _ _) (W.letters k) (fun s ↦ markPhase (spin s) (F.n k * W.R k))
      (fun s ↦ (T s).E k) (h k))
    (hζ : IsTwistMatching ζ spin) (s : ι) (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ t₀ →
      ‖exp (((t : ℂ) * Complex.I) • stagePunctureProjection (ζ s) Y _ (h k)) ∘L
          (W.code spin k s ∘L (T s).T k) -
        (W.code spin k s ∘L (T s).T k) ∘L stripUnitary (X s) t‖ ≤ ε := by
  let _ (k) := tensorPowExactPairing Y Y' (W.m k)
  have _ (k) : IsStandard (tensorPow Y (W.m k)) (dualPow Y' (W.m k)) :=
    isStandard_tensorPowExactPairing Y Y' (W.m k)
  obtain ⟨N₀, hN₀⟩ := exists_norm_exp_sectorHamiltonian_comp_sub_le (C := C) (T₀ := t₀) one_pos hε
  filter_upwards [(tendsto_blocks W hn).eventually_ge_atTop N₀] with k hk t ht
  have : NeZero (F.d k) := ⟨(F.d_pos k).ne'⟩
  have hle := hN₀ P.trials (fun _ ↦ P.c') (tensorPow Y (W.m k)) (dualPow Y' (W.m k))
    (by have := add_two_le_n F hn k; omega) (W.two_le_R k) (W.two_le k) hk (W.card_le k)
    (W.letters k) (W.isObjectCopies k) (fun r ↦ markPhase (spin r) (F.n k * W.R k))
    (fun _ ↦ norm_markPhase _ _) (fun r ↦ (T r).E k) (fun r ↦ (energy_facts (T r) k).1)
    (fun r ↦ (energy_facts (T r) k).2.1.trans_lt (W.energy_lt k)) (ζ s).obj.obj
    (ζ s).obj.property (ζ s).dual (trials_hasGap P (ζ s)) s (ζ s).unitVector
    (trials_selects P hζ s) (markPhase_pow_smul_id hζ s (two_pos.trans_le (W.two_le k))) t ht
  have hU := regroup_unitary (ζ s).obj.obj (ζ s).dual Y (W.m k) (F.n k * W.R k)
    (Nat.mul_assoc _ _ _)
  have htr := norm_evolution_transport hU.1 (hh k (ζ s))
    (sectorComparison (T := P.trials) (ζ s).obj.obj (ζ s).dual (tensorPow Y (W.m k))
      (W.letters k) (two_pos.trans_le (W.two_le_R k))
      (fun r ↦ markPhase (spin r) (F.n k * W.R k)) s (ζ s).unitVector)
    (norm_le_one_of_adjoint_comp_self_eq ((T s).isStarProjection k) ((T s).adjoint_comp_T k))
    ((T s).exp_E_comp_T k t)
  rw [← chargedSiteCode_idleLetters] at htr
  exact htr.trans hle

omit [Fintype ι] in
/-- The rotation of the ring of sites at the puncture `ζ s` by one group acts on the comparison
maps as the rotation of the sector `s` through `1 / n`. `module: sector-ring-heat.rotation` -/
theorem sectorSite_rotation (hζ : IsTwistMatching ζ spin) (s : ι) (k : ℕ) :
    (ringOp (ζ s).dual (ringRotation (ζ s).obj.obj Y Y' (W.size k)).toLinearMap ^
        (W.R k * W.m k)) ∘L (W.code spin k s ∘L (T s).T k) =
      (W.code spin k s ∘L (T s).T k) ∘L (U s (1 / F.n k) : K s →L[ℂ] K s) := by
  have hrot := chargedSiteCode_rotation hζ Y' (idleLetters P (W.letters k))
    (two_pos.trans_le (W.two_le_R k)) s (F.isBinShift k)
  have hphase : Complex.exp (2 * Real.pi * (spin s / F.n k) * Complex.I) *
      Complex.exp (-(2 * Real.pi * (spin s / F.n k)) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    ring_nf
  calc _ = ((ringOp (ζ s).dual (ringRotation (ζ s).obj.obj Y Y' (W.size k)).toLinearMap ^
        (W.R k * W.m k)) ∘L W.code spin k s) ∘L (T s).T k := rfl
    _ = Complex.exp (2 * Real.pi * (spin s / F.n k) * Complex.I) •
        (W.code spin k s ∘L (F.shift k ∘L (T s).T k)) := by rw [hrot]; rfl
    _ = _ := by rw [(T s).shift_comp_T, comp_smul, smul_smul, hphase, one_smul]; rfl

end CategoryTheory.Center
