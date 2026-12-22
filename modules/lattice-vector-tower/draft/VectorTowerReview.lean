import CftAnyons.Results.Limits.VectorHeatLimit
import CftAnyons.Results.Limits.VectorLimit
import CftAnyons.Results.Limits.ObservableLimit
import CftAnyons.Results.Limits.HilbertDirectLimit
import CftAnyons.Results.Limits.EventualSupportAlgebra
import CftAnyons.Results.Limits.BareRotationLimit
import CftAnyons.Results.Carrier.RingClockLocal
import CftAnyons.Results.Carrier.SparseProgram
import CftAnyons.Results.Fusion.StageAlgebra
import CftAnyons.Results.Fusion.RefinementStep
import CftAnyons.Results.Fusion.CollarArithmetic
import CftAnyons.Results.Fusion.GroupCode
import CftAnyons.Results.Fusion.GroupWords
import CftAnyons.Results.Fusion.MarkWave
import CftAnyons.Results.Carrier.NeutralRingIdle
import CftAnyons.Results.Carrier.NeutralRingSchedule
import CftAnyons.Results.Carrier.SiteExistence
import CftAnyons.Results.Fusion.StandardDuals
import CftAnyons.Results.Fusion.DualHalfBraiding
import CftAnyons.Results.Fusion.BankEmbedding
import CftAnyons.Results.Fusion.RingOfBlocks
import CftAnyons.Results.Fusion.LatticeAnnulus
import CftAnyons.Results.Fusion.NaturalFamilyRules
import CftAnyons.Results.Carrier.NeutralRingSpinAction
import CftAnyons.Results.Carrier.NeutralRingHeat
import CftAnyons.Results.Carrier.RingClockFamily
import CftAnyons.Results.Limits.TowerHeatLimit
import CftAnyons.Results.Limits.ExtendedTraceNorm.FiniteDim
import CftAnyons.Results.Carrier.NeutralSpinHeatBound
import CftAnyons.Results.Carrier.TraceNorm
import CftAnyons.ForMathlib.CfcIntertwining
import CftAnyons.ForMathlib.OperatorExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import CftAnyons.Defs.CellArcCompact
import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.Defs.PlaneWaveTower
import CftAnyons.Defs.LocalTower

/-! Lean draft for the tranche `lattice-vector-tower`: L41 §§3, 4 and what L42 §1 takes from them. The design is
`modules/lattice-vector-tower/proposal.md`. The only `sorry` is the proof of `stageStep`, a copy of the output
`refinement-step.step`, whose Lamport proof is accepted and whose Lean is not on `main` yet. -/

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

noncomputable section

universe v u

/-! ## Turn geometry (helpers of `lattice-arcs`) -/

namespace CftAnyons

theorem cellBin_eq_of_mem {M : ℕ} [NeZero M] {i j : ZMod M} {p : OnePoint ℝ}
    (hi : p ∈ cellBin M i) (hj : p ∈ cellBin M j) : i = j := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  obtain ⟨x, hx, rfl⟩ := hi
  obtain ⟨y, hy, he⟩ := hj
  have key (k : ZMod M) (z : ℝ) (hz : z ∈ Ico ((k.val : ℝ) / M) (((k.val + 1 : ℕ) : ℝ) / M)) :
      z ∈ Ico (0 : ℝ) (0 + 1) ∧ (k.val : ℝ) ≤ z * M ∧ z * M < k.val + 1 := by
    have h1 := (div_le_iff₀ hM).1 hz.1
    have h2 := (lt_div_iff₀ hM).1 hz.2
    have h3 : ((k.val : ℝ)) + 1 ≤ M := by exact_mod_cast k.val_lt
    push_cast at h2
    refine ⟨⟨(by positivity : (0 : ℝ) ≤ k.val / M).trans hz.1, ?_⟩, h1, h2⟩
    nlinarith
  obtain ⟨hx0, hx1, hx2⟩ := key i x hx
  obtain ⟨hy0, hy1, hy2⟩ := key j y hy
  obtain rfl := circleTurnPoint_injOn_Ico 0 hy0 hx0 he
  apply ZMod.val_injective
  have h1 : (i.val : ℝ) < j.val + 1 := hx1.trans_lt hy2
  have h2 : (j.val : ℝ) < i.val + 1 := hy1.trans_lt hx2
  have h1' : i.val < j.val + 1 := by exact_mod_cast h1
  have h2' : j.val < i.val + 1 := by exact_mod_cast h2
  omega

/-- The midpoint of a cell lies in the open arc of a run exactly if the cell belongs to the run. -/
theorem midpoint_mem_cellArc {M k : ℕ} [NeZero M] {j : ZMod M} (hk : 0 < k) (hkM : k < M)
    (i : ZMod M) : circleTurnPoint (((i.val : ℝ) + 1 / 2) / M) ∈ cellArc M k j hk hkM ↔
      i ∈ cyclicArc M k j := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hmid : ((i.val : ℝ) + 1 / 2) / M ∈
      Ioo ((i.val : ℝ) / M) (((i.val + 1 : ℕ) : ℝ) / M) := by
    push_cast
    constructor <;> (apply div_lt_div_of_pos_right _ hM; linarith)
  have hbin := mem_image_of_mem circleTurnPoint (Ioo_subset_Ico_self hmid)
  rw [← SetLike.mem_coe, coe_cellArc_eq_interior]
  constructor
  · intro h
    obtain ⟨l, hl, hp⟩ := mem_iUnion₂.1 (interior_subset h)
    rwa [cellBin_eq_of_mem hbin hp]
  · intro h
    have hlt : (i.val : ℝ) / M < ((i.val + 1 : ℕ) : ℝ) / M := hmid.1.trans hmid.2
    have hle : ((i.val + 1 : ℕ) : ℝ) / M < (i.val : ℝ) / M + 1 := by
      have h1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
      push_cast
      rw [add_div, add_lt_add_iff_left, div_lt_one hM]
      exact h1
    refine interior_maximal ?_ (turnPoint_image_Ioo_proper hlt hle).1 (mem_image_of_mem _ hmid)
    exact (image_mono Ioo_subset_Ico_self).trans (subset_iUnion₂_of_subset i h subset_rfl)

theorem cyclicArc_subset_of_cellArc_le {M k k' : ℕ} [NeZero M] {j j' : ZMod M} {hk : 0 < k}
    {hkM : k < M} {hk' : 0 < k'} {hkM' : k' < M}
    (h : cellArc M k j hk hkM ≤ cellArc M k' j' hk' hkM') : cyclicArc M k j ⊆ cyclicArc M k' j' :=
  fun i hi ↦ (midpoint_mem_cellArc hk' hkM' i).1 (h ((midpoint_mem_cellArc hk hkM i).2 hi))

theorem disjoint_cyclicArc_of_cellArc {M k k' : ℕ} [NeZero M] {j j' : ZMod M} {hk : 0 < k}
    {hkM : k < M} {hk' : 0 < k'} {hkM' : k' < M} {I J : ProperArc}
    (hIJ : Disjoint (I : Set (OnePoint ℝ)) J) (h : cellArc M k j hk hkM ≤ I)
    (h' : cellArc M k' j' hk' hkM' ≤ J) : Disjoint (cyclicArc M k j) (cyclicArc M k' j') :=
  Finset.disjoint_left.2 fun i hi hi' ↦ Set.disjoint_left.1 hIJ
    (h ((midpoint_mem_cellArc hk hkM i).2 hi)) (h' ((midpoint_mem_cellArc hk' hkM' i).2 hi'))

/-- The arc of a run whose start is given by any integer. A private lemma of `CollarArithmetic.lean`. -/
theorem coe_cellArc_intCast' (M L : ℕ) [NeZero M] (i : ℤ) (hpos : 0 < L) (hL : L < M) :
    (cellArc M L (i : ZMod M) hpos hL : Set (OnePoint ℝ)) =
      circleTurnPoint '' Ioo ((i : ℝ) / M) (((i : ℝ) + L) / M) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hv : (((i : ZMod M).val : ℕ) : ℝ) = (i : ℝ) - M * ((i / M : ℤ) : ℝ) := by
    have h : (((i : ZMod M).val : ℕ) : ℤ) = i - M * (i / M) := by
      rw [ZMod.val_intCast, Int.emod_def]
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
  have h₁ : (i : ℝ) / M = ((i : ZMod M).val : ℝ) / M + ((i / M : ℤ) : ℝ) := by
    rw [hv]; field_simp; ring
  have h₂ : ((i : ℝ) + L) / M =
      (((i : ZMod M).val + L : ℕ) : ℝ) / M + ((i / M : ℤ) : ℝ) := by
    rw [Nat.cast_add, hv]; field_simp; ring
  have hp (t : ℝ) (q : ℤ) : circleTurnPoint (t + q) = circleTurnPoint t := by
    simp only [circleTurnPoint, mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  rw [h₁, h₂, ← image_add_const_Ioo, image_image]
  simp only [hp]
  rfl

/-- `I ⋐ J` in turns from one cut: with a common chart the ends of `I` lie strictly between those of `J`. -/
theorem ProperArc.CompactlyInside.exists_turns {I J : ProperArc} (h : I.CompactlyInside J) :
    ∃ a a' b' b : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧ b < a + 1 ∧
      (I : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo a' b' ∧
      (J : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo a b := by
  obtain ⟨p, hp⟩ := J.2.2.2
  rw [interior_compl] at hp
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective p
  have hcI : circleTurnPoint c ∉ closure (I : Set (OnePoint ℝ)) :=
    fun hc ↦ hp (subset_closure (h hc))
  obtain ⟨a, b, hca, hab, hbc, hJ⟩ := J.turnArc_of_cut hp
  obtain ⟨a', b', hca', hab', hbc', hI⟩ := I.turnArc_of_cut hcI
  have hcl : closure (I : Set (OnePoint ℝ)) = circleTurnPoint '' Icc a' b' := by
    rw [hI, closure_turnPoint_image_Ioo hab']
  have key : ∀ x ∈ Icc a' b', x ∈ Ioo a b := by
    intro x hx
    have hxJ : circleTurnPoint x ∈ (J : Set (OnePoint ℝ)) :=
      h (by rw [hcl]; exact mem_image_of_mem _ hx)
    rw [hJ] at hxJ
    obtain ⟨y, hy, he⟩ := hxJ
    rwa [← circleTurnPoint_injOn_Ico c ⟨(hca.trans hy.1).le, hy.2.trans hbc⟩
      ⟨hca'.le.trans hx.1, hx.2.trans_lt hbc'⟩ he]
  exact ⟨a, a', b', b, (key a' (left_mem_Icc.2 hab'.le)).1, hab',
    (key b' (right_mem_Icc.2 hab'.le)).2, by linarith, hI, hJ⟩

end CftAnyons

namespace CategoryTheory.Center

section
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-! ## Module `lattice-arcs` -/

/-- The algebra of a proper arc on a ring of `M` sites: the unital star subalgebra of the stage algebra
generated by the arc subalgebras of all runs whose open cell arc lies in `I`. `db: lattice-arc` (proposed) -/
def latticeArc (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) [NeZero M] (I : ProperArc) :
    StarSubalgebra ℂ (StageAlgebra C Y M) :=
  StarAlgebra.adjoin ℂ {a | ∃ (r : ℕ) (j : ZMod M) (hr : 0 < r) (hrM : r < M),
    cellArc M r j hr hrM ≤ I ∧ a ∈ stageArc Y Y' (Nat.add_sub_of_le hrM.le) j}

/-- Isotony. `module: lattice-arcs.mono` -/
theorem latticeArc_mono (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) [NeZero M]
    {I J : ProperArc} (h : I ≤ J) : latticeArc Y Y' M I ≤ latticeArc Y Y' M J :=
  StarAlgebra.adjoin_mono fun _ ⟨r, j, hr, hrM, hI, ha⟩ ↦ ⟨r, j, hr, hrM, hI.trans h, ha⟩

/-- The algebra of a run lies in that of every arc that contains its cell arc. `module: lattice-arcs.run` -/
theorem stageArc_le_latticeArc (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {r l M : ℕ} [NeZero M]
    (h : r + l = M) (j : ZMod M) (hr : 0 < r) (hrM : r < M) {I : ProperArc}
    (hI : cellArc M r j hr hrM ≤ I) : stageArc Y Y' h j ≤ latticeArc Y Y' M I := by
  obtain rfl : l = M - r := by omega
  exact fun a ha ↦ StarAlgebra.subset_adjoin ℂ _ ⟨r, j, hr, hrM, hI, ha⟩

/-- The algebra of an arc lies in that of every proper run whose cell arc contains the arc.
`module: lattice-arcs.le_run` -/
theorem latticeArc_le_stageArc (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {r l M : ℕ} [NeZero M]
    (h : r + l = M) (j : ZMod M) (hr : 0 < r) (hrM : r < M) {I : ProperArc}
    (hI : I ≤ cellArc M r j hr hrM) : latticeArc Y Y' M I ≤ stageArc Y Y' h j :=
  StarAlgebra.adjoin_le fun _ ⟨_, _, _, _, hI', ha⟩ ↦
    stageArc_mono Y Y' _ h _ _ hrM (cyclicArc_subset_of_cellArc_le (hI'.trans hI)) ha

/-- Locality, also at the seam and at the point `∞`. `module: lattice-arcs.commute` -/
theorem latticeArc_commute (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) [NeZero M]
    {I J : ProperArc} (h : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)))
    {a b : StageAlgebra C Y M} (ha : a ∈ latticeArc Y Y' M I) (hb : b ∈ latticeArc Y Y' M J) :
    Commute a b := by
  let S (I : ProperArc) : Set (StageAlgebra C Y M) := {a | ∃ (r : ℕ) (j : ZMod M) (hr : 0 < r)
    (hrM : r < M), cellArc M r j hr hrM ≤ I ∧ a ∈ stageArc Y Y' (Nat.add_sub_of_le hrM.le) j}
  have hS {x y} (hx : x ∈ S I) (hy : y ∈ S J) : Commute x y := by
    obtain ⟨r, j, hr, hrM, hI, hx⟩ := hx
    obtain ⟨r', j', hr', hrM', hJ, hy⟩ := hy
    exact stageArc_commute Y Y' _ _ j j' (disjoint_cyclicArc_of_cellArc h hI hJ) x y hx hy
  have hstar {y} (hy : y ∈ S J) : star y ∈ S J := by
    obtain ⟨r', j', hr', hrM', hJ, hy⟩ := hy
    exact ⟨r', j', hr', hrM', hJ, star_mem hy⟩
  have hle : latticeArc Y Y' M I ≤ StarSubalgebra.centralizer ℂ (S J) :=
    StarAlgebra.adjoin_le fun x hx ↦ (StarSubalgebra.mem_centralizer_iff ℂ).2 fun y hy ↦
      ⟨(hS hx hy).symm.eq, (hS hx (hstar hy)).symm.eq⟩
  have hb' := StarAlgebra.adjoin_le_centralizer_centralizer ℂ (S J) hb
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 hb' a (hle ha)).1

end
end CategoryTheory.Center

/-! ## Module `lattice-collars` -/

namespace CategoryTheory.Center
section
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Eventual angular locality, for star homomorphisms `α k` that enlarge every run of whole groups by at
most `depth * (width - 1)` groups of the next stage at each end. A sequence `x` with
`x (l + 1) = α l (x l)` is the orbit of `x k` under the composites. `module: lattice-collars.eventually` -/
theorem exists_latticeCollar (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n s : ℕ → ℕ}
    [∀ k, NeZero (n k)] [∀ k, NeZero (s k)] (hn : ∀ k, n (k + 1) = 2 * n k) (depth width : ℕ)
    (α : ∀ k, StageAlgebra C Y (n k * s k) →⋆ₐ[ℂ] StageAlgebra C Y (n (k + 1) * s (k + 1)))
    (hα : ∀ (i k : ℕ) (j : ℤ), 0 < k →
      ∀ (hL : s (i + 1) * (2 * k + 2 * (depth * (width - 1))) < n (i + 1) * s (i + 1))
        (hold : s i * k + (n i * s i - s i * k) = n i * s i),
      ∀ a ∈ stageArc Y Y' hold (((s i : ℤ) * j : ℤ) : ZMod (n i * s i)),
        α i a ∈ stageArc Y Y' (Nat.add_sub_of_le hL.le)
          (((s (i + 1) : ℤ) * (2 * j - ((depth * (width - 1) : ℕ) : ℤ)) : ℤ) :
            ZMod (n (i + 1) * s (i + 1))))
    {I J : ProperArc} (hIJ : I.CompactlyInside J) :
    ∃ k₀, ∀ k ≥ k₀, ∀ x : ∀ l, StageAlgebra C Y (n l * s l), x k ∈ latticeArc Y Y' (n k * s k) I →
      (∀ l ≥ k, x (l + 1) = α l (x l)) → ∀ l ≥ k, x l ∈ latticeArc Y Y' (n l * s l) J := by
  obtain ⟨a, a', b', b, haa', hab', hbb', hba, hI, hJ⟩ := hIJ.exists_turns
  generalize hd : depth * (width - 1) = d at hα
  have hpow (k : ℕ) : 2 ^ k ≤ n k := by
    induction k with
    | zero => exact NeZero.pos (n 0)
    | succ k ih => rw [hn, pow_succ]; omega
  -- the group count beats the rounding and the collars of all later stages
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ k ≥ k₀, a < a' - (1 + d) / (n k : ℝ) ∧ b' + (1 + d) / (n k : ℝ) < b := by
    have ht : Tendsto (fun k ↦ (1 + d) / (n k : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto n atTop atTop :=
        tendsto_atTop_mono (fun k ↦ (Nat.lt_two_pow_self (n := k)).le.trans (hpow k)) tendsto_id
      exact (tendsto_natCast_atTop_atTop.comp h1).const_div_atTop _
    obtain ⟨k₀, h⟩ := eventually_atTop.1 (ht.eventually
      (gt_mem_nhds (lt_min (sub_pos.2 haa') (sub_pos.2 hbb'))))
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have := lt_min_iff.1 (h k hk)
    constructor <;> linarith [this.1, this.2]
  refine ⟨k₀, fun k hk x hxk hx ↦ ?_⟩
  obtain ⟨hA, hB⟩ := hk₀ k hk
  have hnpos (l : ℕ) : (0 : ℝ) < n l := by exact_mod_cast NeZero.pos (n l)
  have hspos (l : ℕ) : (0 : ℝ) < s l := by exact_mod_cast NeZero.pos (s l)
  -- the arc of a run of whole groups
  have hcell (l : ℕ) (p : ℤ) (K : ℕ) (h0 : 0 < s l * K) (h1 : s l * K < n l * s l) :
      (cellArc (n l * s l) (s l * K) (((s l : ℤ) * p : ℤ) : ZMod (n l * s l)) h0 h1 :
        Set (OnePoint ℝ)) = circleTurnPoint '' Ioo ((p : ℝ) / n l) (((p : ℝ) + K) / n l) := by
    have hs := (hspos l).ne'
    have hn := (hnpos l).ne'
    rw [coe_cellArc_intCast']
    congr 2
    · push_cast; field_simp
    · push_cast; field_simp
  -- the invariant: `(p - d) / n` and `(p + K + d) / n` do not change
  let A : ℝ := ((⌊(n k : ℝ) * a'⌋ : ℝ) - d) / n k
  let B : ℝ := ((⌈(n k : ℝ) * b'⌉ : ℝ) + d) / n k
  have hAa : a < A := by
    refine hA.trans_le ((le_div_iff₀ (hnpos k)).2 ?_)
    rw [sub_mul, div_mul_cancel₀ _ (hnpos k).ne']
    linarith [Int.lt_floor_add_one ((n k : ℝ) * a')]
  have hBb : B < b := by
    refine lt_of_le_of_lt ((div_le_iff₀ (hnpos k)).2 ?_) hB
    rw [add_mul, div_mul_cancel₀ _ (hnpos k).ne']
    linarith [Int.ceil_lt_add_one ((n k : ℝ) * b')]
  have hprop (l : ℕ) (p : ℤ) (K : ℕ) (h1 : ((p : ℝ) - d) / n l = A)
      (h2 : ((p : ℝ) + K + d) / n l = B) :
      a < (p : ℝ) / n l ∧ ((p : ℝ) + K) / n l < b ∧ s l * K < n l * s l := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have e1 : (p : ℝ) / n l = A + d / n l := by rw [← h1]; ring
    have e2 : ((p : ℝ) + K) / n l = B - d / n l := by rw [← h2]; ring
    have hdn : 0 ≤ (d : ℝ) / n l := div_nonneg hd0 (hnpos l).le
    have h3 : a < (p : ℝ) / n l := by linarith
    have h4 : ((p : ℝ) + K) / n l < b := by linarith
    refine ⟨h3, h4, ?_⟩
    have h5 : (K : ℝ) / n l < 1 := by
      have : ((p : ℝ) + K) / n l = (p : ℝ) / n l + K / n l := add_div _ _ _
      linarith
    have h6 : K < n l := by exact_mod_cast (div_lt_one (hnpos l)).1 h5
    rw [mul_comm (n l)]
    exact Nat.mul_lt_mul_of_pos_left h6 (NeZero.pos (s l))
  have key : ∀ l ≥ k, ∃ (p : ℤ) (K : ℕ) (_ : 0 < K) (h : s l * K + (n l * s l - s l * K) = n l * s l),
      ((p : ℝ) - d) / n l = A ∧ ((p : ℝ) + K + d) / n l = B ∧
      x l ∈ stageArc Y Y' h (((s l : ℤ) * p : ℤ) : ZMod (n l * s l)) := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base =>
      have hfl : (⌊(n k : ℝ) * a'⌋ : ℝ) ≤ n k * a' := Int.floor_le _
      have hce : (n k : ℝ) * b' ≤ ⌈(n k : ℝ) * b'⌉ := Int.le_ceil _
      have hlt : ⌊(n k : ℝ) * a'⌋ < ⌈(n k : ℝ) * b'⌉ := by
        have : (n k : ℝ) * a' < n k * b' := mul_lt_mul_of_pos_left hab' (hnpos k)
        exact_mod_cast (hfl.trans_lt (this.trans_le hce))
      obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
      have hK0 : 0 < K := by omega
      have hKr : (⌊(n k : ℝ) * a'⌋ : ℝ) + K = ⌈(n k : ℝ) * b'⌉ := by
        have : ⌊(n k : ℝ) * a'⌋ + (K : ℤ) = ⌈(n k : ℝ) * b'⌉ := by omega
        exact_mod_cast this
      have h2 : ((⌊(n k : ℝ) * a'⌋ : ℝ) + K + d) / n k = B := by rw [hKr]
      have hp := hprop k _ K rfl h2
      refine ⟨⌊(n k : ℝ) * a'⌋, K, hK0, Nat.add_sub_of_le hp.2.2.le, rfl, h2, ?_⟩
      refine latticeArc_le_stageArc Y Y' _ _ (Nat.mul_pos (NeZero.pos (s k)) hK0) hp.2.2 ?_ hxk
      rw [← SetLike.coe_subset_coe, hcell, hI, hKr]
      exact image_mono (Ioo_subset_Ioo ((div_le_iff₀' (hnpos k)).2 hfl)
        ((le_div_iff₀' (hnpos k)).2 hce))
    | succ l hl ih =>
      obtain ⟨p, K, hK, h, h1, h2, hm⟩ := ih
      have hnl : (n (l + 1) : ℝ) = 2 * n l := by rw [hn]; push_cast; ring
      have h1' : (((2 * p - (d : ℤ) : ℤ) : ℝ) - d) / n (l + 1) = A := by
        rw [← h1, hnl]; push_cast; field_simp; ring
      have h2' : (((2 * p - (d : ℤ) : ℤ) : ℝ) + ((2 * K + 2 * d : ℕ) : ℝ) + d) / n (l + 1) = B := by
        rw [← h2, hnl]; push_cast; field_simp; ring
      have hL := (hprop (l + 1) _ _ h1' h2').2.2
      refine ⟨2 * p - (d : ℤ), 2 * K + 2 * d, by omega, Nat.add_sub_of_le hL.le, h1', h2', ?_⟩
      rw [hx l hl]
      exact hα l K p hK hL h _ hm
  intro l hl
  obtain ⟨p, K, hK, h, h1, h2, hm⟩ := key l hl
  obtain ⟨h3, h4, h5⟩ := hprop l p K h1 h2
  refine stageArc_le_latticeArc Y Y' h _ (Nat.mul_pos (NeZero.pos (s l)) hK) h5 ?_ hm
  rw [← SetLike.coe_subset_coe, hcell, hJ]
  exact image_mono (Ioo_subset_Ioo h3.le h4.le)

end
end CategoryTheory.Center

/-! ## Module `clock-group-code` -/

namespace CategoryTheory.Center
section
open CftAnyons.UnitChart

/-- The regrouped group copies are orthonormal copies of the unit. `module: clock-group-code.copies` -/
theorem isUnitCopies_groupCopies {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {Y : C} {n R d b₀ : ℕ}
    [NeZero n] (hR : 0 < R) {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y b₀)} (hb : IsUnitCopies b) :
    IsUnitCopies fun p ↦ groupCopies b p ≫ (blockPowerIso Y b₀ R).hom := by
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have h := (idleComparison_groups (tensorPow Y b₀) hR hb).1
  have hu : (blockPowerIso Y b₀ R).hom ≫ (blockPowerIso Y b₀ R).hom† = 𝟙 _ := by
    rw [blockPowerIso_isUnitary Y b₀ R]; simp
  have key (p q) : (groupCopies b p ≫ (blockPowerIso Y b₀ R).hom) ≫
      (groupCopies b q ≫ (blockPowerIso Y b₀ R).hom)† = groupCopies b p ≫ (groupCopies b q)† := by
    rw [DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hu]
  exact ⟨fun p ↦ (key p p).trans (h.1 p), fun p q hpq ↦ (key p q).trans (h.2 p q hpq)⟩

/-- The comparison map of the clock, regrouped from `n * R` blocks of `b₀` sites to `n` groups of `R * b₀`
sites, is the group code of the regrouped group copies with the uniform mark wave.
`module: clock-group-code.comparison` -/
theorem idleComparison_comp_blockPowerIso {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y : C) {n R d b₀ : ℕ} [NeZero n] (hR : 0 < R)
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y b₀)} (hb : IsUnitCopies b) (w : ZMod n → Fin d) :
    letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    (idleComparison (tensorPow Y b₀) hR b (spinWordBasis n d w) :
        𝟙_ C ⟶ tensorPow (tensorPow Y b₀) (n * R)) ≫
        (blockPowerIso Y b₀ (n * R)).hom ≫ eqToHom (by rw [Nat.mul_assoc]) =
      groupCode (fun p ↦ groupCopies b p ≫ (blockPowerIso Y b₀ R).hom) (markWave n R)
        (spinWordBasis n d w) := by
  have hgroups := letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    (idleComparison_groups (tensorPow Y b₀) hR hb).2 w
  have key (u : Fin n → Fin d × Option (Fin R)) :
      (unitWord (groupCopies b) n u ≫ (blockPowerIso (tensorPow Y b₀) R n).hom) ≫
          (blockPowerIso Y b₀ (n * R)).hom ≫ eqToHom (by rw [Nat.mul_assoc]) =
        unitWord (fun p ↦ groupCopies b p ≫ (blockPowerIso Y b₀ R).hom) n u ≫
          (blockPowerIso Y (R * b₀) n).hom := by
    let ℓ (p : Fin d × Option (Fin R)) (i : Fin R) : Letter n R (Fin d) :=
      idleLetter (p.2 = some i) (if i.val = 0 then some p.1 else none)
    have h1 : unitWord (groupCopies b) n u = unitWord (unitWord b R) n (fun p ↦ ℓ (u p)) := by
      rw [← unitWord_id_comp (groupCopies b), ← unitWord_id_comp (unitWord b R)]
      rfl
    have h2 (p) : groupCopies b p = unitWord id R (fun i ↦ b (ℓ p i)) := (unitWord_id_comp b R _).symm
    rw [h1, unitWord_unitWord_comp_blockPowerIso, ← unitWord_id_comp b,
      ← unitWord_id_comp (fun p ↦ groupCopies b p ≫ (blockPowerIso Y b₀ R).hom)]
    simp only [h2]
    rw [unitWord_unitWord_blockPowerIso Y b₀ R n (fun p i ↦ b (ℓ (u p) i)), Category.assoc]
  have hw : spinWordBasis n d w = EuclideanSpace.single w (1 : ℂ) := by simp [spinWordBasis]
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  rw [groupCode_markWave, hw]
  let c : ℝ := (Real.sqrt (n * R : ℕ))⁻¹
  let vec : 𝟙_ C ⟶ tensorPow (tensorPow Y b₀) (n * R) := ∑ g : Fin n, ∑ i : Fin R,
    (unitWord (groupCopies b) n (fun l ↦ (w (ZMod.finEquiv n l), if l = g then some i else none)) ≫
      (blockPowerIso (tensorPow Y b₀) R n).hom)
  have h : (idleComparison (tensorPow Y b₀) hR b (EuclideanSpace.single w 1) :
      𝟙_ C ⟶ tensorPow (tensorPow Y b₀) (n * R)) = (c : ℂ) • vec := by
    refine Eq.trans hgroups ?_
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) (E := RingSpace (𝟙_ (Center C)) (𝟙_ C)
      (tensorPow Y b₀) (n * R)) c vec
  refine (congrArg (· ≫ (blockPowerIso Y b₀ (n * R)).hom ≫ eqToHom (by rw [Nat.mul_assoc])) h).trans ?_
  change ((c : ℂ) • vec) ≫ _ = _
  rw [Linear.smul_comp, Preadditive.sum_comp]
  refine congrArg ((c : ℂ) • ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ key _

end
end CategoryTheory.Center

/-! ## Module `clock-group-code`, second part, and module `site-spin-lift` -/

namespace CategoryTheory.Center
open CftAnyons.UnitChart

section Site
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Regrouping of a ring of `N` blocks of `m` sites as a ring of `M = N * m` sites.
`db: site-regrouping` (proposed) -/
def siteRegroup (z : Center C) (a' : C) [ExactPairing z.1 a'] (Y : C) (m N : ℕ) {M : ℕ} (h : N * m = M) :
    RingSpace z a' (tensorPow Y m) N →L[ℂ] RingSpace z a' Y M :=
  LinearMap.toContinuousLinearMap (E := RingSpace z a' (tensorPow Y m) N) (F' := RingSpace z a' Y M)
    (Linear.rightComp ℂ z.1 ((blockPowerIso Y m N).hom ≫ eqToHom (congrArg (tensorPow Y) h)))

theorem siteRegroup_apply (z : Center C) (a' : C) [ExactPairing z.1 a'] (Y : C) (m N : ℕ) {M : ℕ}
    (h : N * m = M) (f : z.1 ⟶ tensorPow (tensorPow Y m) N) :
    siteRegroup z a' Y m N h f =
      (f ≫ (blockPowerIso Y m N).hom ≫ eqToHom (congrArg (tensorPow Y) h) : z.1 ⟶ tensorPow Y M) := rfl

/-- The regrouping is unitary. `module: site-spin-lift.regroup` -/
theorem siteRegroup_unitary (z : Center C) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] (Y : C)
    (m N : ℕ) {M : ℕ} (h : N * m = M) :
    adjoint (siteRegroup z a' Y m N h) ∘L siteRegroup z a' Y m N h = 1 ∧
      siteRegroup z a' Y m N h ∘L adjoint (siteRegroup z a' Y m N h) = 1 := by
  subst h
  obtain ⟨W, hW⟩ := exists_blockPower_linearIsometryEquiv z a' Y m N
  have h : siteRegroup z a' Y m N rfl = (W : RingSpace z a' (tensorPow Y m) N →L[ℂ] _) := by
    ext1 f
    refine (siteRegroup_apply z a' Y m N rfl f).trans ?_
    rw [eqToHom_refl, Category.comp_id]
    exact (hW f).symm
  rw [h]
  constructor
  · ext1 x
    simp [LinearIsometryEquiv.adjoint_eq_symm]
  · ext1 x
    simp [LinearIsometryEquiv.adjoint_eq_symm]

/-- The adjoint of an arc operator. -/
theorem adjoint_ringOp_arcOp' (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ} (h : m + n = M)
    (j : ℤ) (T : tensorPow Y m ⟶ tensorPow Y m) :
    adjoint (ringOp a' (arcOp z Y Y' h j T)) = ringOp a' (arcOp z Y Y' h j (T†)) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [ringSpace_inner, ringSpace_inner]
  have := traceForm_arcOp z hz a' Y Y' h j (T†) f g
  rwa [DaggerCategory.dagger_dagger] at this

/-- A block gate is a natural family on the ring of `M` sites. -/
theorem exists_siteGate (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m N M a l a₁ l₁ : ℕ} [NeZero M]
    (hM : N * m = M) (h : a + l = N) (ha : a₁ = a * m) (h' : a₁ + l₁ = M) (j : ℤ) (i : ZMod M)
    (hi : i = ((j * m : ℤ) : ZMod M)) (T : tensorPow (tensorPow Y m) a ⟶ tensorPow (tensorPow Y m) a) :
    letI := tensorPowExactPairing Y Y' m
    ∃ x ∈ stageArc Y Y' h' i, ∀ (p : Puncture C),
      block ((stageEquiv Y M x : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p ∘L
          siteRegroup p.obj.obj p.dual Y m N hM =
        siteRegroup p.obj.obj p.dual Y m N hM ∘L
          ringOp p.dual (arcOp p.obj.obj (tensorPow Y m) (dualPow Y' m) h j T) := by
  subst hM ha hi
  obtain rfl : l₁ = l * m := by
    have : a * m + l * m = N * m := by rw [← h, Nat.add_mul]
    omega
  obtain ⟨S, hS, h2⟩ := exists_mem_arcSubalgebra_blockArc Y Y' h h' j T
  refine ⟨(stageEquiv Y (N * m)).symm S, ?_, fun p ↦ ?_⟩
  · rw [stageArc, StarSubalgebra.mem_comap]
    simpa using hS
  · ext1 f
    have h3 (g : p.obj.obj.1 ⟶ tensorPow (tensorPow Y m) N) :
        siteRegroup p.obj.obj p.dual Y m N rfl g = (g ≫ (blockPowerIso Y m N).hom :
          p.obj.obj.1 ⟶ tensorPow Y (N * m)) :=
      (siteRegroup_apply _ _ Y m N rfl g).trans (by rw [eqToHom_refl, Category.comp_id])
    have h4 := h2 p f
    rw [StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact (congrArg _ (h3 f)).trans (h4.trans (h3 _).symm)

/-- The comparison map on the ring of sites: the group code of the regrouped group copies with the uniform
mark wave. `db: site-code` (proposed) -/
def siteCode {Y : C} {n R m d : ℕ} [NeZero n] (b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)) :
    SpinWords n d →L[ℂ] NeutralRing C Y (n * (R * m)) :=
  groupCode (fun p ↦ groupCopies b p ≫ (blockPowerIso Y m R).hom) (markWave n R)

theorem siteRegroup_comp_idleComparison (Y : C) {n R m d : ℕ} [NeZero n] (hR : 0 < R)
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)} (hb : IsUnitCopies b) :
    letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) (Nat.mul_assoc n R m) ∘L
      idleComparison (tensorPow Y m) hR b = siteCode b := by
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  refine wordBasis_ext (b := spinWordBasis n d) fun w ↦ ?_
  exact idleComparison_comp_blockPowerIso Y hR hb w

/-- `module: clock-group-code.isometry` -/
theorem siteCode_isometry {Y : C} {n R m d : ℕ} [NeZero n] (hR : 0 < R)
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)} (hb : IsUnitCopies b) :
    adjoint (siteCode b) ∘L siteCode b = 1 :=
  groupCode_isometry (isUnitCopies_groupCopies hR hb) (markWave_norm hR)

theorem norm_le_of_blocks {Y : C} {M : ℕ} (x : StageAlgebra C Y M) {c : ℝ}
    (h : ∀ p : Puncture C, ‖block ((stageEquiv Y M x : naturalFamilyAlgebra C Y M) :
      PunctureSum C Y M →L[ℂ] _) p p‖ ≤ c) : ‖x‖ ≤ c := by
  have : Nonempty (Puncture C) := ⟨Puncture.unit⟩
  rw [← norm_stageEquiv Y M x]
  exact (norm_eq_iSup_block (stageEquiv Y M x).2).trans_le (ciSup_le h)

/-- An operator that a unitary carries to an operator of norm at most `c` has norm at most `c`. -/
theorem norm_le_of_comp_unitary {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {W : E →L[ℂ] F}
    (h1 : adjoint W ∘L W = 1) (h2 : W ∘L adjoint W = 1) {S : F →L[ℂ] F} {T : E →L[ℂ] E}
    (h : S ∘L W = W ∘L T) : ‖S‖ ≤ ‖T‖ := by
  have hW (x) : ‖W x‖ = ‖x‖ := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self W).2 h1 x
  have hW' (x) : ‖adjoint W x‖ = ‖x‖ := by
    rw [← hW]; exact congrArg norm (DFunLike.congr_fun h2 x)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hx : S x = W (T (adjoint W x)) :=
    (congrArg S (DFunLike.congr_fun h2 x).symm).trans (DFunLike.congr_fun h (adjoint W x))
  rw [hx, hW, ← hW' x]
  exact T.le_opNorm _

/-- Compressions of an operator and its adjoint to an invariant isometric copy are adjoint to each other. -/
theorem eq_adjoint_of_comp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {W : E →L[ℂ] F} (hW : adjoint W ∘L W = 1)
    {S : F →L[ℂ] F} {O B : E →L[ℂ] E} (h1 : S ∘L W = W ∘L O) (h2 : adjoint S ∘L W = W ∘L B) :
    B = adjoint O := by
  calc B = (adjoint W ∘L W) ∘L B := by rw [hW]; rfl
    _ = adjoint W ∘L (adjoint S ∘L W) := by rw [h2]; rfl
    _ = adjoint (S ∘L W) ∘L W := by rw [ContinuousLinearMap.adjoint_comp]; rfl
    _ = adjoint O ∘L (adjoint W ∘L W) := by rw [h1, ContinuousLinearMap.adjoint_comp]; rfl
    _ = _ := by rw [hW]; rfl

/-- The lift of a spin operator on `r` bins from the bin `j` to the ring of sites: it lies in the algebra
of the `r` groups, has at most the norm of the operator at all punctures together, and acts on the code as
the operator, as does its adjoint. `module: site-spin-lift.lift` -/
theorem exists_siteLift (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d r l : ℕ} [NeZero n]
    [NeZero (n * (R * m))] (hR : 0 < R) {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)}
    (hb : IsUnitCopies b) (hr : r < n) (h : R * m * r + l = n * (R * m)) (j : ℤ)
    (O : SpinWords n d →L[ℂ] SpinWords n d)
    (hO : IsBinSupportedOn (spinWordBasis n d) (cyclicArc n r (j : ZMod n) : Set (ZMod n)) O) :
    ∃ x ∈ stageArc Y Y' h ((((R * m : ℕ) : ℤ) * j : ℤ) : ZMod (n * (R * m))), ‖x‖ ≤ ‖O‖ ∧
      stageProjection Y _ x ∘L siteCode b = siteCode b ∘L O ∧
      stageProjection Y _ (star x) ∘L siteCode b = siteCode b ∘L adjoint O := by
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  let _ := tensorPowExactPairing Y Y' m
  have : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  obtain ⟨A, hA, hAO⟩ := exists_eq_spinArc hr j O hO
  have hrR : r * R + (n * R - r * R) = n * R := Nat.add_sub_of_le (Nat.mul_le_mul_right R hr.le)
  obtain ⟨x, hx, hblock⟩ := exists_siteGate Y Y' (m := m) (Nat.mul_assoc n R m) hrR
    (show R * m * r = r * R * m by ring) h (j * R) ((((R * m : ℕ) : ℤ) * j : ℤ) : ZMod (n * (R * m)))
    (by congr 1; push_cast; ring) (spinGate b A)
  obtain ⟨hdag, hnorm⟩ := spinGate_spec hR hb A
  let W := siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) (Nat.mul_assoc n R m)
  let G (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :=
    ringOp (𝟙_ C) (arcOp (𝟙_ (Center C)) (tensorPow Y m) (dualPow Y' m) hrR (j * R) (spinGate b A))
  let D := idleComparison (tensorPow Y m) hR b
  let S : RingSpace (𝟙_ (Center C)) (𝟙_ C) Y (n * (R * m)) →L[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) Y (n * (R * m)) :=
    stageProjection Y (n * (R * m)) x
  have hWD : W ∘L D = siteCode b := siteRegroup_comp_idleComparison Y hR hb
  have hW := siteRegroup_unitary (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) (Nat.mul_assoc n R m)
  have hz : (𝟙_ (Center C)).2.IsUnitary := (Puncture.unit (C := C)).obj.property
  have hS : S ∘L W = W ∘L G A := by
    have := hblock Puncture.unit
    change stageProjection Y (n * (R * m)) x ∘L _ = _
    rw [stageProjection_apply]
    exact this
  have hG (A) : G A ∘L D = D ∘L spinArc j A := spinGate_comp_idleComparison _ (dualPow Y' m) hR hr hrR hb j A
  have hGs : adjoint (G A) = G (adjoint A) := by
    refine (adjoint_ringOp_arcOp' _ hz (𝟙_ C) (tensorPow Y m) (dualPow Y' m) hrR (j * R) (spinGate b A)).trans ?_
    rw [hdag]
  have hSs : adjoint S ∘L W = W ∘L G (adjoint A) := by
    rw [← hGs]
    calc adjoint S ∘L W = (W ∘L adjoint W) ∘L adjoint S ∘L W := by rw [hW.2]; rfl
      _ = W ∘L adjoint (S ∘L W) ∘L W := by rw [ContinuousLinearMap.adjoint_comp]; rfl
      _ = W ∘L adjoint (G A) ∘L (adjoint W ∘L W) := by rw [hS, ContinuousLinearMap.adjoint_comp]; rfl
      _ = _ := by rw [hW.1]; rfl
  have h1 : S ∘L (W ∘L D) = (W ∘L D) ∘L O := by
    calc _ = (S ∘L W) ∘L D := rfl
      _ = W ∘L (G A ∘L D) := by rw [hS]; rfl
      _ = _ := by rw [hG, ← hA]; rfl
  have h2 : adjoint S ∘L (W ∘L D) = (W ∘L D) ∘L spinArc j (adjoint A) := by
    calc _ = (adjoint S ∘L W) ∘L D := rfl
      _ = W ∘L (G (adjoint A) ∘L D) := by rw [hSs]; rfl
      _ = _ := by rw [hG]; rfl
  rw [hWD] at h1 h2
  have h3 : spinArc j (adjoint A) = adjoint O := eq_adjoint_of_comp (siteCode_isometry hR hb) h1 h2
  refine ⟨x, hx, ?_, h1, ?_⟩
  · refine (norm_le_of_blocks x fun p ↦ ?_).trans hAO
    have hWp := siteRegroup_unitary p.obj.obj p.dual Y m (n * R) (Nat.mul_assoc n R m)
    exact (norm_le_of_comp_unitary hWp.1 hWp.2 (hblock p)).trans
      (hnorm p.obj.obj p.obj.property p.dual (dualPow Y' m) hrR (j * R))
  · rw [map_star, ← h3]
    exact h2

end Site
end CategoryTheory.Center

/-! ## Module `spin-tower-repad`, and the towers -/

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The projections of a finite spin tower increase. -/
theorem FiniteSpinTower.P_comp_P_of_le {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) {k l : ℕ} (h : k ≤ l) : T.P l ∘L T.P k = T.P k := by
  induction l, h using Nat.le_induction with
  | base => exact (T.isStarProjection k).isIdempotentElem
  | succ l h ih =>
    calc T.P (l + 1) ∘L T.P k = T.P (l + 1) ∘L (T.P l ∘L T.P k) := by rw [ih]
      _ = (T.P (l + 1) ∘L T.P l) ∘L T.P k := rfl
      _ = T.P k := by rw [T.P_succ_comp, ih]

/-- The encodings of a finite spin tower are partial isometries. -/
theorem FiniteSpinTower.T_comp_P {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) : T.T k ∘L T.P k = T.T k := by
  have hP : T.P k ∘L T.P k = T.P k := (T.isStarProjection k).isIdempotentElem
  have hs : adjoint (T.P k) = T.P k := (T.isStarProjection k).isSelfAdjoint
  have h (ξ : H) : T.T k ξ - T.T k (T.P k ξ) = 0 := by
    rw [← map_sub, ← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right]
    have h1 : adjoint (T.T k) (T.T k (ξ - T.P k ξ)) = T.P k (ξ - T.P k ξ) :=
      DFunLike.congr_fun (T.adjoint_comp_T k) _
    have h2 : T.P k (T.P k ξ) = T.P k ξ := DFunLike.congr_fun hP ξ
    rw [h1, map_sub, h2, sub_self, inner_zero_right]
  ext1 ξ
  exact (sub_eq_zero.1 (h ξ)).symm

/-! ### Module `spin-tower-repad` -/

section Repad
open scoped ComplexOrder

/-- The complementary energies are nonnegative. -/
theorem FiniteSpinTower.c_nonneg {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) : 0 ≤ T.c k := by
  have h := (T.K_nonneg k).trans (T.K_le k)
  obtain ⟨w⟩ : Nonempty (ZMod (T.n k) → Fin (T.d k)) := ⟨fun _ ↦ ⟨0, T.d_pos k⟩⟩
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.1 h).re_inner_nonneg_right
    (EuclideanSpace.single w (1 : ℂ))
  rw [smul_apply, one_apply_eq_self, inner_smul_right, EuclideanSpace.inner_single_left] at h1
  simpa using h1

private theorem norm_le_of_le_smul_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {K : E →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ K) (h : K ≤ (c : ℂ) • 1) : ‖K‖ ≤ c := by
  refine (CStarAlgebra.norm_le_iff_le_algebraMap K hc h0).2 (h.trans_eq ?_)
  ext1 x
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) c x).symm

/-- The energy operators are bounded by the complementary energies. `module: spin-tower-repad.norm` -/
theorem FiniteSpinTower.norm_K_le {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) : ‖T.K k‖ ≤ T.c k :=
  norm_le_of_le_smul_one (T.c_nonneg k) (T.K_nonneg k) (T.K_le k)

theorem FiniteSpinTower.energy_facts {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) :
    let Q := T.T k ∘L adjoint (T.T k)
    IsStarProjection Q ∧ Q ∘L T.T k = T.T k ∧ T.K k ∘L Q = Q ∘L T.K k ∧
      T.K k ∘L (1 - Q) = (T.c k : ℂ) • (1 - Q) ∧ T.shift k ∘L Q = Q ∘L T.shift k := by
  intro Q
  have hQT : Q ∘L T.T k = T.T k := by
    rw [ContinuousLinearMap.comp_assoc, T.adjoint_comp_T, T.T_comp_P]
  have hQs : adjoint Q = Q := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hQQ : Q ∘L Q = Q := by
    change Q ∘L (T.T k ∘L adjoint (T.T k)) = _
    rw [← ContinuousLinearMap.comp_assoc, hQT]
  have hTQ : adjoint (T.T k) ∘L Q = adjoint (T.T k) := by
    have := congrArg adjoint hQT
    rwa [ContinuousLinearMap.adjoint_comp, hQs] at this
  have hK : IsSelfAdjoint (T.K k) := .of_nonneg (T.K_nonneg k)
  let E := NormedSpace.exp (-T.K k)
  let B := T.T k ∘L (X ^ (1 : ℝ)) ∘L adjoint (T.T k)
  have hE : E = B + (Real.exp (-T.c k) : ℂ) • (1 - Q) := by
    have h := T.exp_neg_K k 1 zero_le_one
    have e : (-((1 : ℝ) : ℂ)) • T.K k = -T.K k := by rw [Complex.ofReal_one]; exact neg_one_smul ℂ (T.K k)
    rwa [e, one_mul] at h
  have hQB : Q ∘L B = B := by
    change Q ∘L (T.T k ∘L _) = _
    rw [← ContinuousLinearMap.comp_assoc, hQT]
  have hBQ : B ∘L Q = B := by
    change (T.T k ∘L (X ^ (1 : ℝ)) ∘L adjoint (T.T k)) ∘L Q = _
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hTQ]
  have hEs : IsSelfAdjoint E := IsSelfAdjoint.exp hK.neg
  have hlog : cfc Real.log E = -T.K k := CFC.log_exp (-T.K k) hK.neg
  have hQQ' : Q * Q = Q := hQQ
  have hQB' : Q * B = B := hQB
  have hBQ' : B * Q = B := hBQ
  have hEQ : E * Q = Q * E := by
    rw [hE, add_mul, mul_add, hQB', hBQ', smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hQQ']
    simp
  have hEQ' : E * (1 - Q) = (1 - Q) * algebraMap ℝ _ (Real.exp (-T.c k)) := by
    rw [hE, add_mul, mul_sub, hBQ', smul_mul_assoc, (IsIdempotentElem.one_sub hQQ').eq, ← Algebra.commutes,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc]
    rw [mul_one, sub_self, zero_add, one_mul]
    ext1 x
    simp only [smul_apply]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  have hlog2 : cfc Real.log (algebraMap ℝ (SpinWords (T.n k) (T.d k) →L[ℂ] SpinWords (T.n k) (T.d k))
      (Real.exp (-T.c k))) = algebraMap ℝ _ (-T.c k) := by
    rw [cfc_algebraMap, Real.log_exp]
  refine ⟨⟨hQQ, hQs⟩, hQT, ?_, ?_, ?_⟩
  · have := cfc_real_comp_of_comp_eq hEs hEs hEQ Real.log
    rw [hlog] at this
    simpa using this
  · have := cfc_real_comp_of_comp_eq hEs (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all _)) hEQ' Real.log
    rw [hlog, hlog2] at this
    ext1 x
    have h := DFunLike.congr_fun this x
    simp only [ContinuousLinearMap.comp_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, neg_apply, map_neg, neg_inj] at h ⊢
    rw [h, map_smul_of_tower]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  · have h1 : T.shift k ∘L T.T k = T.T k ∘L (Rot (1 / T.n k) : H →L[ℂ] H) := T.shift_comp_T k
    have hs := (T.isBinShift k).adjoint_comp
    have hu : (Rot (1 / T.n k) : H →L[ℂ] H) ∘L adjoint (Rot (1 / T.n k) : H →L[ℂ] H) = 1 :=
      Unitary.coe_mul_star_self _
    have h2 : adjoint (T.shift k) ∘L T.T k = T.T k ∘L adjoint (Rot (1 / T.n k) : H →L[ℂ] H) := by
      calc _ = adjoint (T.shift k) ∘L (T.T k ∘L (Rot (1 / T.n k) : H →L[ℂ] H)) ∘L
            adjoint (Rot (1 / T.n k) : H →L[ℂ] H) := by
            rw [ContinuousLinearMap.comp_assoc, hu]; rfl
        _ = (adjoint (T.shift k) ∘L T.shift k) ∘L T.T k ∘L adjoint (Rot (1 / T.n k) : H →L[ℂ] H) := by
            rw [← h1]; rfl
        _ = _ := by rw [hs]; rfl
    have h3 : adjoint (T.T k) ∘L T.shift k =
        (Rot (1 / T.n k) : H →L[ℂ] H) ∘L adjoint (T.T k) := by
      have := congrArg adjoint h2
      simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using this
    change T.shift k ∘L (T.T k ∘L adjoint (T.T k)) = (T.T k ∘L adjoint (T.T k)) ∘L T.shift k
    rw [ContinuousLinearMap.comp_assoc, h3, ← ContinuousLinearMap.comp_assoc, h1]
    rfl

/-- The complementary energies of a finite spin tower can be raised at will.
`module: spin-tower-repad.repad` -/
theorem FiniteSpinTower.exists_repad {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (c' : ℕ → ℝ) (hc : ∀ k, T.c k ≤ c' k) :
    ∃ T' : FiniteSpinTower A Rot X, T'.n = T.n ∧ T'.d = T.d ∧ T'.P = T.P ∧ T'.c = c' := by
  let Q (k : ℕ) := T.T k ∘L adjoint (T.T k)
  let K' (k : ℕ) := T.K k + ((c' k - T.c k : ℝ) : ℂ) • (1 - Q k)
  have hf (k : ℕ) := T.energy_facts k
  have h1Q (k : ℕ) : IsStarProjection (1 - Q k) := (hf k).1.one_sub
  have hdc (k : ℕ) : (0 : ℂ) ≤ ((c' k - T.c k : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.2 (hc k)
  have hexpQ (k : ℕ) (z : ℂ) : NormedSpace.exp (z • K' k) ∘L Q k = Q k ∘L NormedSpace.exp (z • T.K k) := by
    apply exp_comp_eq_comp_exp
    have h : K' k ∘L Q k = Q k ∘L T.K k := by
      have h0 : (1 - Q k) ∘L Q k = 0 := by
        change (1 - Q k) * Q k = 0
        rw [sub_mul, one_mul, (hf k).1.isIdempotentElem.eq, sub_self]
      change (T.K k + ((c' k - T.c k : ℝ) : ℂ) • (1 - Q k)) ∘L Q k = _
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, h0, smul_zero, add_zero]
      exact (hf k).2.2.1
    rw [ContinuousLinearMap.smul_comp, h, ContinuousLinearMap.comp_smul]
  have hexpQ' (k : ℕ) (z : ℂ) : NormedSpace.exp (z • K' k) ∘L (1 - Q k) =
      NormedSpace.exp (z * c' k) • (1 - Q k) := by
    ext1 x
    refine exp_apply_of_apply_eq_smul _ _ _ ?_
    have h : K' k ∘L (1 - Q k) = (c' k : ℂ) • (1 - Q k) := by
      change (T.K k + ((c' k - T.c k : ℝ) : ℂ) • (1 - Q k)) * (1 - Q k) = _
      rw [add_mul, smul_mul_assoc, (h1Q k).isIdempotentElem.eq]
      refine (congrArg (· + _) (hf k).2.2.2.1).trans ?_
      rw [← add_smul]
      congr 1
      push_cast
      ring
    have := DFunLike.congr_fun h x
    change z • (K' k) ((1 - Q k) x) = (z * c' k) • (1 - Q k) x
    refine (congrArg (z • ·) this).trans ?_
    exact smul_smul _ _ _
  refine ⟨{ T with
    K := K'
    c := c'
    K_nonneg := fun k ↦ add_nonneg (T.K_nonneg k) (smul_nonneg (hdc k) (h1Q k).nonneg)
    K_le := fun k ↦ ?_
    shift_comp_K := fun k ↦ ?_
    exp_neg_K := fun k t ht ↦ ?_
    exp_K_comp_T := fun k t ↦ ?_
    tendsto_complement := fun t ht ↦ ?_ }, rfl, rfl, rfl, rfl⟩
  · have h := add_le_add (T.K_le k) (smul_le_smul_of_nonneg_left (h1Q k).le_one (hdc k))
    refine h.trans_eq ?_
    refine (add_smul _ _ _).symm.trans ?_
    congr 1
    push_cast
    ring
  · change T.shift k ∘L (T.K k + _ • (1 - Q k)) = (T.K k + _ • (1 - Q k)) ∘L T.shift k
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, T.shift_comp_K,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp, (hf k).2.2.2.2]
    rfl
  · have h : NormedSpace.exp (-(t : ℂ) • K' k) = NormedSpace.exp (-(t : ℂ) • K' k) ∘L Q k +
        NormedSpace.exp (-(t : ℂ) • K' k) ∘L (1 - Q k) := by
      rw [← ContinuousLinearMap.comp_add, add_sub_cancel]; rfl
    have hT := T.exp_neg_K k t ht
    have hq := (hf k).2.1
    have h0 : Q k ∘L (1 - Q k) = 0 := by
      change Q k * (1 - Q k) = 0
      rw [mul_sub, mul_one, (hf k).1.isIdempotentElem.eq, sub_self]
    change NormedSpace.exp (-(t : ℂ) • K' k) = _
    rw [h, hexpQ, hexpQ', hT, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (congrArg₂ (· + ·) rfl ((congrArg _ h0).trans (smul_zero _))).trans ?_
      rw [add_zero, ← ContinuousLinearMap.comp_assoc, hq]
    · refine congrArg (· • (1 - Q k)) ?_
      rw [← Complex.exp_eq_exp_ℂ]
      push_cast
      ring_nf
  · have hq := (hf k).2.1
    calc _ = NormedSpace.exp (((t : ℂ) * Complex.I) • K' k) ∘L (Q k ∘L T.T k) := by rw [hq]
      _ = (NormedSpace.exp (((t : ℂ) * Complex.I) • K' k) ∘L Q k) ∘L T.T k := rfl
      _ = Q k ∘L (NormedSpace.exp (((t : ℂ) * Complex.I) • T.K k) ∘L T.T k) := by rw [hexpQ]; rfl
      _ = (Q k ∘L T.T k) ∘L stripUnitary X t := by rw [T.exp_K_comp_T]; rfl
      _ = _ := by rw [hq]
  · refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) (T.tendsto_complement t ht)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (hc k) ht.le))) (by positivity)

/-- A finite spin tower without its first stage. `module: spin-tower-repad.tail` -/
theorem FiniteSpinTower.exists_tail {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) :
    ∃ T' : FiniteSpinTower A Rot X, ∀ k, T'.n k = T.n (k + 1) ∧ T'.d k = T.d (k + 1) ∧
      T'.P k = T.P (k + 1) ∧ T'.c k = T.c (k + 1) := by
  refine ⟨{
    n := fun k ↦ T.n (k + 1)
    n_succ := fun k ↦ T.n_succ (k + 1)
    d := fun k ↦ T.d (k + 1)
    d_pos := fun k ↦ T.d_pos (k + 1)
    P := fun k ↦ T.P (k + 1)
    isStarProjection := fun k ↦ T.isStarProjection (k + 1)
    P_succ_comp := fun k ↦ T.P_succ_comp (k + 1)
    tendsto_P := fun ξ ↦ (T.tendsto_P ξ).comp (tendsto_add_atTop_nat 1)
    P_vacuum := fun k ↦ T.P_vacuum (k + 1)
    T := fun k ↦ T.T (k + 1)
    adjoint_comp_T := fun k ↦ T.adjoint_comp_T (k + 1)
    shift := fun k ↦ T.shift (k + 1)
    isBinShift := fun k ↦ T.isBinShift (k + 1)
    shift_comp_T := fun k ↦ T.shift_comp_T (k + 1)
    K := fun k ↦ T.K (k + 1)
    c := fun k ↦ T.c (k + 1)
    K_nonneg := fun k ↦ T.K_nonneg (k + 1)
    K_le := fun k ↦ T.K_le (k + 1)
    shift_comp_K := fun k ↦ T.shift_comp_K (k + 1)
    exp_neg_K := fun k ↦ T.exp_neg_K (k + 1)
    exp_K_comp_T := fun k ↦ T.exp_K_comp_T (k + 1)
    tendsto_complement := fun t ht ↦ (T.tendsto_complement t ht).comp (tendsto_add_atTop_nat 1)
    depth := T.depth
    width := T.width
    circuit := fun k ↦ T.circuit (k + 1)
    summable := (summable_nat_add_iff 1).2 T.summable
    lift := fun I J h a k ↦ T.lift I J h a (k + 1)
    eventually_isBinSupportedOn := fun I J h a ↦
      (tendsto_add_atTop_nat 1).eventually (T.eventually_isBinSupportedOn I J h a)
    norm_lift_le := fun I J h a k ↦ T.norm_lift_le I J h a (k + 1)
    adjoint_lift := fun I J h a k ↦ T.adjoint_lift I J h a (k + 1)
    tendsto_lift := fun I J h a ξ ↦ (T.tendsto_lift I J h a ξ).comp (tendsto_add_atTop_nat 1) },
    fun k ↦ ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Every net with a finite spin tower has one with at least two bins and with a quadratic energy off the
code, as `neutral-ring-heat` and L57 (6) need. `module: spin-tower-repad.ready` -/
theorem FiniteSpinTower.exists_ready {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) :
    ∃ T' : FiniteSpinTower A Rot X, 2 ≤ T'.n 0 ∧ ∀ k, (T'.n k : ℝ) ^ 2 ≤ T'.c k := by
  obtain ⟨T₁, h₁⟩ := T.exists_tail
  obtain ⟨T₂, hn, -, -, hc⟩ := T₁.exists_repad (fun k ↦ max (T₁.c k) ((T₁.n k : ℝ) ^ 2))
    fun k ↦ le_max_left _ _
  refine ⟨T₂, ?_, fun k ↦ ?_⟩
  · rw [hn, (h₁ 0).1, T.n_succ]
    have := NeZero.pos (T.n 0)
    omega
  · rw [hn, hc]
    exact le_max_right _ _

end Repad

/-- Isometries `c k` of the spin spaces into Hilbert spaces `K k` that carry the refinement circuits to
isometries `V k` make a stage tower with the comparison maps `c k ∘L T.T k`. -/
theorem FiniteSpinTower.exists_stageTower {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] [∀ k, CompleteSpace (K k)]
    (c : ∀ k, SpinWords (T.n k) (T.d k) →L[ℂ] K k) (hc : ∀ k, adjoint (c k) ∘L c k = 1)
    (V : ∀ k, K k →ₗᵢ[ℂ] K (k + 1))
    (hV : ∀ k, (V k).toContinuousLinearMap ∘L c k = c (k + 1) ∘L (T.circuit k).op) :
    ∃ S : StageTower K H, (∀ k, S.Λ k = c k ∘L T.T k) ∧ S.V = V := by
  have hnc (k) (x) : ‖c k x‖ = ‖x‖ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (c k)).2 (hc k) x
  have hP (k) : adjoint (c k ∘L T.T k) ∘L (c k ∘L T.T k) = T.P k := by
    calc _ = adjoint (T.T k) ∘L (adjoint (c k) ∘L c k) ∘L T.T k := by
          rw [ContinuousLinearMap.adjoint_comp]; rfl
      _ = T.P k := by rw [hc]; exact T.adjoint_comp_T k
  have hnT (k) (ξ : H) : ‖T.T k ξ‖ = ‖T.P k ξ‖ := by
    have hPP : T.P k (T.P k ξ) = T.P k ξ :=
      DFunLike.congr_fun (T.isStarProjection k).isIdempotentElem ξ
    have hs : adjoint (T.P k) = T.P k := (T.isStarProjection k).isSelfAdjoint
    have h1 : adjoint (T.T k) (T.T k ξ) = T.P k ξ := DFunLike.congr_fun (T.adjoint_comp_T k) ξ
    have h : ⟪T.T k ξ, T.T k ξ⟫_ℂ = ⟪T.P k ξ, T.P k ξ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, h1, ← ContinuousLinearMap.adjoint_inner_right,
        hs, hPP]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖T.T k ξ‖ ^ 2 = ‖T.P k ξ‖ ^ 2 := by exact_mod_cast h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'
  refine ⟨{ Λ := fun k ↦ c k ∘L T.T k, norm_le_one := fun k ↦ ?_, tendsto_norm := fun ξ ↦ ?_,
            comp_adjoint_comp_self := fun k ↦ ?_, proj_comp_proj_of_le := fun k l h ↦ ?_,
            V := V, summable_norm_sub := ?_ }, fun _ ↦ rfl, rfl⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    change ‖c k (T.T k ξ)‖ ≤ _
    rw [hnc, hnT, one_mul]
    exact ((T.P k).le_opNorm ξ).trans
      (mul_le_of_le_one_left (norm_nonneg _) (T.isStarProjection k).norm_le)
  · have h : (fun k ↦ ‖(c k ∘L T.T k) ξ‖) = fun k ↦ ‖T.P k ξ‖ :=
      funext fun k ↦ (hnc k _).trans (hnT k ξ)
    rw [h]
    exact (T.tendsto_P ξ).norm
  · rw [hP, ContinuousLinearMap.comp_assoc, T.T_comp_P]
  · rw [hP, hP, T.P_comp_P_of_le h]
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) T.summable
    have h : (V k).toContinuousLinearMap ∘L (c k ∘L T.T k) -
        (c (k + 1) ∘L T.T (k + 1)) ∘L (adjoint (c k ∘L T.T k) ∘L (c k ∘L T.T k)) =
        c (k + 1) ∘L ((T.circuit k).op ∘L T.T k - T.T (k + 1) ∘L T.P k) := by
      rw [hP, ← ContinuousLinearMap.comp_assoc, hV, ContinuousLinearMap.comp_sub]
      rfl
    rw [h]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    exact (hnc _ _).trans_le (ContinuousLinearMap.le_opNorm _ ξ)

end CftAnyons

namespace CategoryTheory.Center
section
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The observable tower of the stage algebras: `StageAlgebra C Y (M k)` acts on the neutral ring of `M k` sites
by the stage projection, and the maps `α k` are given. `db: stage-observables` (proposed) -/
abbrev stageObservables {Y : C} {M : ℕ → ℕ} (S : StageTower (fun k ↦ NeutralRing C Y (M k)) H)
    (α : ∀ k, StageAlgebra C Y (M k) →⋆ₐ[ℂ] StageAlgebra C Y (M (k + 1)))
    (hα : ∀ k, Function.Injective (α k))
    (hV : ∀ k a, stageProjection Y (M (k + 1)) (α k a) ∘L (S.V k).toContinuousLinearMap =
      (S.V k).toContinuousLinearMap ∘L stageProjection Y (M k) a) : S.Observables where
  𝔄 k := StageAlgebra C Y (M k)
  α := α
  injective_α := hα
  π k := stageProjection Y (M k)
  π_α_comp_V := hV

open CftAnyons.UnitChart in
/-- The lattice vector tower. `module: lattice-stage-tower.tower` -/
theorem exists_latticeStageTower (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (R m : ℕ → ℕ) [∀ k, NeZero (R k)] [∀ k, NeZero (m k)] (hR : ∀ k, R k ∣ R (k + 1))
    (hm : ∀ k, m k * R k < 2 * m (k + 1) * R (k + 1))
    (b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow D.obj.1 (m k)))
    (hb : ∀ k, IsUnitCopies (b k)) :
    ∃ (S : StageTower (fun k ↦ NeutralRing C D.obj.1 (T.n k * (R k * m k))) H)
      (α : ∀ k, StageAlgebra C D.obj.1 (T.n k * (R k * m k)) →⋆ₐ[ℂ]
        StageAlgebra C D.obj.1 (T.n (k + 1) * (R (k + 1) * m (k + 1))))
      (hα : ∀ k, Function.Injective (α k))
      (hV : ∀ k a, stageProjection D.obj.1 _ (α k a) ∘L (S.V k).toContinuousLinearMap =
        (S.V k).toContinuousLinearMap ∘L stageProjection D.obj.1 _ a),
      (∀ k, S.Λ k = siteCode (b k) ∘L T.T k) ∧
      (∀ k, (S.V k).toContinuousLinearMap ∘L siteCode (b k) =
        siteCode (b (k + 1)) ∘L (T.circuit k).op) ∧
      ∃ L : (stageObservables S α hα hV).Local,
        ∀ k I, L.arc k I = latticeArc D.obj.1 D'.obj.1 (T.n k * (R k * m k)) I := by
  have hR0 (k) : 0 < R k := NeZero.pos (R k)
  have step (k : ℕ) := stageStep D D' hD i hi (T.n_succ k) (t := R k * m k)
    (s := R (k + 1) * m (k + 1)) (by linarith [hm k, mul_comm (R k) (m k), mul_comm (R (k + 1)) (m (k + 1))])
    (hR0 k) (hR0 (k + 1)) ((hR k).mul_left 2) (isUnitCopies_groupCopies (hR0 k) (hb k))
    (isUnitCopies_groupCopies (hR0 (k + 1)) (hb (k + 1))) (T.circuit k)
  choose V α hinj hπ hC hcollar using step
  obtain ⟨S, hΛ, rfl⟩ := T.exists_stageTower (fun k ↦ siteCode (b k))
    (fun k ↦ siteCode_isometry (hR0 k) (hb k)) V hC
  refine ⟨S, α, hinj, hπ, hΛ, hC, ⟨fun k I ↦ latticeArc D.obj.1 D'.obj.1 _ I,
    fun k I J h ↦ latticeArc_mono _ _ _ h, fun k I J h x hx y hy ↦ latticeArc_commute _ _ _ h hx hy,
    fun I J hIJ ↦ ?_⟩, fun _ _ ↦ rfl⟩
  obtain ⟨k₀, h⟩ := exists_latticeCollar D.obj.1 D'.obj.1 (n := T.n) (s := fun k ↦ R k * m k) T.n_succ
    T.depth T.width α hcollar hIJ
  refine eventually_atTop.2 ⟨k₀, fun k hk l hkl a ha ↦ ?_⟩
  let O := stageObservables S α hinj hπ
  let x (l : ℕ) : StageAlgebra C D.obj.1 (T.n l * (R l * m l)) :=
    if h : k ≤ l then O.carry h a else 0
  have hx (l) (h : k ≤ l) : x l = O.carry h a := dite_eq_left h
  have := h k hk x (by rw [hx k le_rfl, O.carry_refl]; exact ha)
    (fun l hl ↦ by rw [hx l hl, hx (l + 1) (Nat.le_succ_of_le hl), O.carry_succ hl]; rfl) l hkl
  rwa [hx l hkl] at this

open CftAnyons.UnitChart in
/-- The cell arc of a run of whole groups on the ring of sites is that of the run of bins. -/
theorem cellArc_groups {n s r : ℕ} [NeZero n] [NeZero (n * s)] (j : ℤ) (hr : 0 < r) (hrn : r < n)
    (h0 : 0 < s * r) (h1 : s * r < n * s) :
    cellArc (n * s) (s * r) (((s : ℤ) * j : ℤ) : ZMod (n * s)) h0 h1 = cellArc n r (j : ZMod n) hr hrn := by
  have key (a : ℕ) (i : ZMod (n * s)) (ha : a = r * s) (hi : i = ((j * s : ℤ) : ZMod (n * s)))
      (h0 : 0 < a) (h1 : a < n * s) : cellArc (n * s) a i h0 h1 = cellArc n r (j : ZMod n) hr hrn := by
    subst ha hi
    exact cellArc_mul j hr hrn h0 h1
  exact key _ _ (Nat.mul_comm _ _) (by rw [mul_comm (s : ℤ) j]) h0 h1

open CftAnyons.UnitChart in
/-- Local representatives: the site lifts of the spin lifts of the tower represent the local observables of
the net, for the operator and its adjoint, with the bound `‖a‖`. `module: lattice-representatives.represents` -/
theorem represents_latticeArc (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    {R m : ℕ → ℕ} [∀ k, NeZero (R k)] [∀ k, NeZero (m k)]
    {b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y (m k))} (hb : ∀ k, IsUnitCopies (b k))
    (S : StageTower (fun k ↦ NeutralRing C Y (T.n k * (R k * m k))) H)
    (α : ∀ k, StageAlgebra C Y (T.n k * (R k * m k)) →⋆ₐ[ℂ]
      StageAlgebra C Y (T.n (k + 1) * (R (k + 1) * m (k + 1))))
    (hα : ∀ k, Function.Injective (α k))
    (hV : ∀ k a, stageProjection Y _ (α k a) ∘L (S.V k).toContinuousLinearMap =
      (S.V k).toContinuousLinearMap ∘L stageProjection Y _ a)
    (hΛ : ∀ k, S.Λ k = siteCode (b k) ∘L T.T k) (L : (stageObservables S α hα hV).Local)
    (hL : ∀ k I, L.arc k I = latticeArc Y Y' (T.n k * (R k * m k)) I) : L.Represents A := by
  classical
  intro I₀ I hI a ha
  have hR0 (k) : 0 < R k := NeZero.pos (R k)
  let φ (k : ℕ) := T.lift I₀ I hI ⟨a, ha⟩ k
  let good (k : ℕ) (x : StageAlgebra C Y (T.n k * (R k * m k))) : Prop :=
    x ∈ latticeArc Y Y' (T.n k * (R k * m k)) I ∧ ‖x‖ ≤ ‖a‖ ∧
      stageProjection Y _ x ∘L siteCode (b k) = siteCode (b k) ∘L φ k ∧
      stageProjection Y _ (star x) ∘L siteCode (b k) = siteCode (b k) ∘L adjoint (φ k)
  have hgood : ∀ᶠ k in atTop, ∃ x, good k x := by
    filter_upwards [T.eventually_isBinSupportedOn I₀ I hI ⟨a, ha⟩] with k hk
    obtain ⟨j, r, hr, hrn, hJ, hO⟩ := hk
    have hs : 0 < R k * m k := NeZero.pos _
    have hj : ((j.val : ℤ) : ZMod (T.n k)) = j := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have h1 : R k * m k * r < T.n k * (R k * m k) := by
      rw [mul_comm (T.n k)]; exact Nat.mul_lt_mul_of_pos_left hrn hs
    obtain ⟨x, hx, hn, h⟩ := exists_siteLift Y Y' (hR0 k) (hb k) hrn (Nat.add_sub_of_le h1.le) (j.val : ℤ)
      (φ k) (by rw [hj]; exact hO)
    refine ⟨x, ?_, hn.trans (T.norm_lift_le I₀ I hI ⟨a, ha⟩ k), h⟩
    refine stageArc_le_latticeArc Y Y' _ _ (Nat.mul_pos hs hr) h1 ?_ hx
    rw [cellArc_groups _ hr hrn, hj]
    exact subset_closure.trans hJ
  let x (k : ℕ) : StageAlgebra C Y (T.n k * (R k * m k)) := if h : ∃ x, good k x then h.choose else 0
  have hx : ∀ᶠ k in atTop, good k (x k) := by
    filter_upwards [hgood] with k hk
    have : x k = hk.choose := dite_eq_left hk
    rw [this]
    exact hk.choose_spec
  have hnc (k) (ψ) : ‖siteCode (b k) ψ‖ = ‖ψ‖ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (siteCode (b k))).2 (siteCode_isometry (hR0 k) (hb k)) ψ
  have key (k : ℕ) (y : NeutralRing C Y (T.n k * (R k * m k)) →L[ℂ] NeutralRing C Y (T.n k * (R k * m k)))
      (O : SpinWords (T.n k) (T.d k) →L[ℂ] SpinWords (T.n k) (T.d k)) (c : H →L[ℂ] H) (ξ : H)
      (h : y ∘L siteCode (b k) = siteCode (b k) ∘L O) :
      ‖y (S.Λ k ξ) - S.Λ k (c ξ)‖ = ‖O (T.T k ξ) - T.T k (c ξ)‖ := by
    rw [hΛ, ← hnc k, map_sub]
    exact congrArg (fun v ↦ ‖v - siteCode (b k) (T.T k (c ξ))‖) (DFunLike.congr_fun h (T.T k ξ))
  refine ⟨x, ‖a‖, ?_, fun k ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · filter_upwards [hx] with k hk
    rw [hL]
    exact hk.1
  · by_cases h : ∃ x, good k x
    · have : x k = h.choose := dite_eq_left h
      rw [this]
      exact h.choose_spec.2.1
    · have : x k = 0 := dite_eq_right h
      rw [this]
      exact norm_zero.trans_le (norm_nonneg a)
  · refine (T.tendsto_lift I₀ I hI ⟨a, ha⟩ ξ).congr' ?_
    filter_upwards [hx] with k hk
    exact (key k _ (φ k) a ξ hk.2.2.1).symm
  · refine (T.tendsto_lift I₀ I hI (star ⟨a, ha⟩) ξ).congr' ?_
    filter_upwards [hx] with k hk
    have h := hk.2.2.2
    rw [show adjoint (φ k) = T.lift I₀ I hI (star ⟨a, ha⟩) k from T.adjoint_lift I₀ I hI ⟨a, ha⟩ k] at h
    exact (key k _ _ (adjoint a) ξ h).symm

end
end CategoryTheory.Center

/-! ## Heat: general facts (helpers of `lattice-ring-heat`) -/

namespace CftAnyons
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_exp_le_exp_norm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
    (x : 𝔸) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖x‖
  refine tsum_of_norm_bounded hs.hasSum fun n ↦ ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

/-- An energy shift of an element of a C⋆-algebra after which its heat is contractive tends to zero
along a sequence whose heats are bounded by `exp (t ε)` eventually for every `ε`. -/
theorem exists_shift {𝔄 : ℕ → Type*} [∀ k, CStarAlgebra (𝔄 k)] (a : ∀ k, 𝔄 k)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((-t : ℂ) • a k)‖ ≤ Real.exp (t * ε)) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ k (t : ℝ), 0 ≤ t → ‖NormedSpace.exp ((-t : ℂ) • (a k + (δ k : ℂ) • (1 : 𝔄 k)))‖ ≤ 1 := by
  let D (k : ℕ) : Set ℝ := {δ | 0 ≤ δ ∧ ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp ((-t : ℂ) • a k)‖ ≤ Real.exp (t * δ)}
  have hcl (k) : IsClosed (D k) := by
    have : D k = Ici 0 ∩ ⋂ t : ℝ, ⋂ _ : 0 ≤ t,
        {δ | ‖NormedSpace.exp ((-t : ℂ) • a k)‖ ≤ Real.exp (t * δ)} := by
      ext δ; simp [D]
    rw [this]
    exact isClosed_Ici.inter (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (by fun_prop))
  have hne (k) : (D k).Nonempty := by
    refine ⟨‖a k‖, norm_nonneg _, fun t ht ↦ ?_⟩
    cases subsingleton_or_nontrivial (𝔄 k)
    · rw [Subsingleton.elim (NormedSpace.exp _) (0 : 𝔄 k), norm_zero]; positivity
    · have h1 := norm_exp_le_exp_norm ((-t : ℂ) • a k)
      rwa [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht] at h1
  have hbd (k) : BddBelow (D k) := ⟨0, fun _ h ↦ h.1⟩
  have hmem (k) : sInf (D k) ∈ D k := (hcl k).csInf_mem (hne k) (hbd k)
  refine ⟨fun k ↦ sInf (D k), fun k ↦ (hmem k).1, ?_, fun k t ht ↦ ?_⟩
  · refine tendsto_order.2 ⟨fun x hx ↦ .of_forall fun k ↦ hx.trans_le (hmem k).1, fun x hx ↦ ?_⟩
    filter_upwards [h (x / 2) (half_pos hx)] with k hk
    exact (csInf_le (hbd k) ⟨(half_pos hx).le, hk⟩).trans_lt (half_lt_self hx)
  · have h1 := (hmem k).2 t ht
    let _ : NormedAlgebra ℚ (𝔄 k) := .restrictScalars ℚ ℂ _
    have hc : Commute ((-t : ℂ) • a k) (((-t * sInf (D k) : ℝ) : ℂ) • (1 : 𝔄 k)) :=
      (Commute.one_right _).smul_right _
    have he : NormedSpace.exp ((-t : ℂ) • (a k + ((sInf (D k) : ℝ) : ℂ) • (1 : 𝔄 k))) =
        ((Real.exp (-t * sInf (D k)) : ℝ) : ℂ) • NormedSpace.exp ((-t : ℂ) • a k) := by
      have e1 : (-t : ℂ) • (a k + ((sInf (D k) : ℝ) : ℂ) • (1 : 𝔄 k)) =
          (-t : ℂ) • a k + ((-t * sInf (D k) : ℝ) : ℂ) • (1 : 𝔄 k) := by
        rw [smul_add, smul_smul]; push_cast; rfl
      have e2 : NormedSpace.exp (((-t * sInf (D k) : ℝ) : ℂ) • (1 : 𝔄 k)) =
          ((Real.exp (-t * sInf (D k)) : ℝ) : ℂ) • (1 : 𝔄 k) := by
        rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
          ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
      rw [e1, NormedSpace.exp_add_of_commute hc, e2, mul_smul_comm, mul_one]
    rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp (-t * sInf (D k)) * Real.exp (t * sInf (D k)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp

/-- A self-adjoint exponential of norm at most one is a positive injective contraction. -/
theorem exp_heat_facts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : E →L[ℂ] E} (hS : IsSelfAdjoint S) (h : ‖NormedSpace.exp S‖ ≤ 1) :
    0 ≤ NormedSpace.exp S ∧ NormedSpace.exp S ≤ 1 ∧ Function.Injective ⇑(NormedSpace.exp S) := by
  have h0 : 0 ≤ NormedSpace.exp S := hS.exp_nonneg
  refine ⟨h0, (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).1 h, ?_⟩
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  obtain ⟨u, hu⟩ := NormedSpace.isUnit_exp S
  let v : E →L[ℂ] E := (u⁻¹ : (E →L[ℂ] E)ˣ)
  have hv : v * NormedSpace.exp S = 1 := by rw [← hu]; exact u.inv_mul
  exact Function.LeftInverse.injective (g := v) fun x ↦ DFunLike.congr_fun hv x


theorem traceNorm_eq_re_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {S : E →L[ℂ] E} (hS : 0 ≤ S) :
    traceNorm S = (LinearMap.trace ℂ E (S : E →ₗ[ℂ] E)).re := by
  have h := congrArg Complex.re (traceNorm_of_nonneg S hS)
  rwa [Complex.ofReal_re] at h

theorem traceNorm_exp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {K : E →L[ℂ] E} (hK : 0 ≤ K) (t : ℝ) :
    traceNorm (NormedSpace.exp (-t • K)) =
      (LinearMap.trace ℂ E (NormedSpace.exp (-t • K) : E →L[ℂ] E)).re := by
  have h1 : IsSelfAdjoint K := .of_nonneg hK
  have hs : IsSelfAdjoint (-t • K) := IsSelfAdjoint.smul (.all _) h1
  exact traceNorm_eq_re_trace hs.exp_nonneg

theorem exp_real_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : E →L[ℂ] E) (t : ℝ) : NormedSpace.exp (-t • K) = NormedSpace.exp (-(t : ℂ) • K) := by
  refine congrArg NormedSpace.exp ?_
  ext1 x
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (-t) (K x)).trans (by push_cast; rfl)

/-- The estimate of `tendsto_heat` at one stage. -/
theorem traceNorm_smul_sub_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] {C : F →L[ℂ] E} (hC : adjoint C ∘L C = 1) (G : E →L[ℂ] E)
    {S Z Q : F →L[ℂ] F} (hQ : IsStarProjection Q) {r c M : ℝ} (hr : 0 ≤ r) (hS : S = Z + (r : ℂ) • (1 - Q))
    (hM : traceNorm S ≤ M) :
    traceNorm ((c : ℂ) • G - C ∘L Z ∘L adjoint C) ≤
      |c - 1| * (traceNorm (G - C ∘L S ∘L adjoint C) + M) + traceNorm (G - C ∘L S ∘L adjoint C) +
        Module.finrank ℂ F * r := by
  have hCn : ‖C‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self C).2 hC x, one_mul]
  have hconj (O : F →L[ℂ] F) : traceNorm (C ∘L O ∘L adjoint C) ≤ traceNorm O := by
    refine (traceNorm_comp_comp_le _ _ _).trans ?_
    have h1 : ‖adjoint C‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map C).trans_le hCn
    have h0 := traceNorm_nonneg O
    calc ‖C‖ * traceNorm O * ‖adjoint C‖ ≤ 1 * traceNorm O * 1 := by gcongr
      _ = _ := by ring
  have hQt : traceNorm (1 - Q) ≤ Module.finrank ℂ F := by
    have h2 := traceNorm_eq_re_trace hQ.nonneg
    rw [traceNorm_eq_re_trace hQ.one_sub.nonneg, toLinearMap_sub, map_sub, toLinearMap_one,
      LinearMap.trace_one, Complex.sub_re, ← h2, Complex.natCast_re]
    linarith [traceNorm_nonneg Q]
  have hGt : traceNorm G ≤ traceNorm (G - C ∘L S ∘L adjoint C) + M := by
    have : G = (G - C ∘L S ∘L adjoint C) + C ∘L S ∘L adjoint C := by abel
    calc traceNorm G = traceNorm ((G - C ∘L S ∘L adjoint C) + C ∘L S ∘L adjoint C) := by rw [← this]
      _ ≤ _ := (traceNorm_add_le _ _).trans (add_le_add le_rfl ((hconj S).trans hM))
  have hdec : (c : ℂ) • G - C ∘L Z ∘L adjoint C =
      (((c - 1 : ℝ) : ℂ) • G + (G - C ∘L S ∘L adjoint C)) + (r : ℂ) • (C ∘L (1 - Q) ∘L adjoint C) := by
    have h1 : C ∘L S ∘L adjoint C = C ∘L Z ∘L adjoint C + (r : ℂ) • (C ∘L (1 - Q) ∘L adjoint C) := by
      rw [hS, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul]
    rw [h1]
    push_cast
    rw [sub_smul, one_smul]
    abel
  rw [hdec]
  refine (traceNorm_add_le _ _).trans (add_le_add ((traceNorm_add_le _ _).trans (add_le_add ?_ le_rfl)) ?_)
  · rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hGt (abs_nonneg _)
  · rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hr, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hconj _).trans hQt) hr

/-- Heats that approximate the spin heats on isometric copies of the spin spaces approximate the net heat
through the encodings, also after factors that tend to one. -/
theorem FiniteSpinTower.tendsto_heat {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℂ (E k)] [∀ k, FiniteDimensional ℂ (E k)] [∀ k, CompleteSpace (E k)]
    (C : ∀ k, SpinWords (T.n k) (T.d k) →L[ℂ] E k) (hC : ∀ k, adjoint (C k) ∘L C k = 1)
    (G : ∀ k, E k →L[ℂ] E k) {t : ℝ} (ht : 0 < t) (hX : extendedTraceNorm (X ^ t) ≠ ⊤)
    (hG : Tendsto (fun k ↦ traceNorm (G k - C k ∘L NormedSpace.exp (-t • T.K k) ∘L adjoint (C k)))
      atTop (𝓝 0)) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun k ↦ extendedTraceNorm ((c k : ℂ) • G k -
      (C k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (C k ∘L T.T k))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := T.exists_trace_exp_le ht hX
  let g (k) := traceNorm (G k - C k ∘L NormedSpace.exp (-t • T.K k) ∘L adjoint (C k))
  let F (k) := |c k - 1| * (g k + M) + g k + (T.d k : ℝ) ^ T.n k * Real.exp (-(t * T.c k))
  have hF : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ |c k - 1|) atTop (𝓝 0) := by
      simpa using (hc.sub_const 1).abs
    have h2 := ((h1.mul (hG.add_const M)).add hG).add (T.tendsto_complement t ht)
    simpa [F, g] using h2
  have hle (k) : traceNorm ((c k : ℂ) • G k -
      (C k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (C k ∘L T.T k)) ≤ F k := by
    have hS : NormedSpace.exp (-t • T.K k) = T.T k ∘L (X ^ t) ∘L adjoint (T.T k) +
        ((Real.exp (-(t * T.c k)) : ℝ) : ℂ) • (1 - T.T k ∘L adjoint (T.T k)) :=
      (exp_real_smul (T.K k) t).trans (T.exp_neg_K k t ht.le)
    have h := traceNorm_smul_sub_le (hC k) (G k) (c := c k) (T.energy_facts k).1 (Real.exp_pos _).le hS
      ((traceNorm_exp_eq (T.K_nonneg k) t).trans_le (hM k))
    have h4 : (Module.finrank ℂ (SpinWords (T.n k) (T.d k)) : ℝ) = (T.d k : ℝ) ^ T.n k := by
      simp [SpinWords, ZMod.card]
    rw [h4] at h
    rw [ContinuousLinearMap.adjoint_comp]
    exact h
  have h0 : Tendsto (fun k ↦ ENNReal.ofReal (F k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k ↦ zero_le) fun k ↦ ?_
  change extendedTraceNorm _ ≤ _
  rw [extendedTraceNorm_eq_traceNorm]
  exact ENNReal.ofReal_le_ofReal (hle k)

end CftAnyons

/-! ## Module `site-clock-hamiltonian` -/

namespace CategoryTheory.Center
section
open CftAnyons.UnitChart
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- `S` is the Hamiltonian of L41 on the ring of `M = n R m` sites: at every puncture it is the clock
Hamiltonian of the ring of `n R` blocks of `m` sites with the program of `K`, after the regrouping.
`db: site-hamiltonian` (proposed) -/
def IsSiteHamiltonian (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ} [NeZero n]
    (hR : 0 < R) (h : 2 ≤ n * R) (e : n * R * m = M) (b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m))
    (K : SpinWords n d →L[ℂ] SpinWords n d) (S : StageAlgebra C Y M) : Prop :=
  letI := tensorPowExactPairing Y Y' m
  ∀ p : Puncture C, block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p ∘L
      siteRegroup p.obj.obj p.dual Y m (n * R) e =
    siteRegroup p.obj.obj p.dual Y m (n * R) e ∘L
      clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h (programOnData hR K)

/-- The definition determines the element. `module: site-clock-hamiltonian.unique` -/
theorem IsSiteHamiltonian.unique {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ} [NeZero n]
    {hR : 0 < R} {h : 2 ≤ n * R} {e : n * R * m = M} {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)}
    {K : SpinWords n d →L[ℂ] SpinWords n d} {S S' : StageAlgebra C Y M}
    (hS : IsSiteHamiltonian Y Y' hR h e b K S) (hS' : IsSiteHamiltonian Y Y' hR h e b K S') : S = S' := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine norm_le_of_blocks _ fun p ↦ (norm_le_zero_iff.2 ?_)
  have hW := (siteRegroup_unitary p.obj.obj p.dual Y m (n * R) e).2
  have h1 := (hS p).trans (hS' p).symm
  have h2 : block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p =
      block ((stageEquiv Y M S' : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p := by
    have h3 := congrArg (· ∘L adjoint (siteRegroup p.obj.obj p.dual Y m (n * R) e)) h1
    simp only [ContinuousLinearMap.comp_assoc, hW] at h3
    exact h3
  rw [map_sub]
  change block ((stageEquiv Y M S : PunctureSum C Y M →L[ℂ] _) - (stageEquiv Y M S' : PunctureSum C Y M →L[ℂ] _)) p p = 0
  refine Eq.trans ?_ (sub_eq_zero.2 h2)
  rfl

theorem isSiteHamiltonian_iff_of_rfl {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d : ℕ} [NeZero n]
    {hR : 0 < R} {h : 2 ≤ n * R} {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)}
    {K : SpinWords n d →L[ℂ] SpinWords n d} {S : StageAlgebra C Y (n * R * m)} :
    IsSiteHamiltonian Y Y' hR h rfl b K S ↔ letI := tensorPowExactPairing Y Y' m
      ∀ (p : Puncture C) (f : RingSpace p.obj.obj p.dual (tensorPow Y m) (n * R)),
        block ((stageEquiv Y _ S : naturalFamilyAlgebra C Y _) : PunctureSum C Y (n * R * m) →L[ℂ] _) p p
          (f ≫ (blockPowerIso Y m (n * R)).hom) =
        (clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h (programOnData hR K) f ≫
          (blockPowerIso Y m (n * R)).hom : RingSpace p.obj.obj p.dual Y (n * R * m)) := by
  have h3 (p : Puncture C) (g : p.obj.obj.1 ⟶ tensorPow (tensorPow Y m) (n * R)) :
      siteRegroup p.obj.obj p.dual Y m (n * R) rfl g = (g ≫ (blockPowerIso Y m (n * R)).hom :
        p.obj.obj.1 ⟶ tensorPow Y (n * R * m)) :=
    (siteRegroup_apply _ _ Y m (n * R) rfl g).trans (by rw [eqToHom_refl, Category.comp_id])
  refine forall_congr' fun p ↦ ⟨fun H f ↦ ?_, fun H ↦ ?_⟩
  · exact (congrArg _ (h3 p f)).symm.trans ((DFunLike.congr_fun H f).trans (h3 p _))
  · ext1 f
    exact (congrArg _ (h3 p f)).trans ((H f).trans (h3 p _).symm)

/-- The Hamiltonian exists, is self-adjoint and is a sum of terms on two neighbouring blocks, one for each
block. `module: site-clock-hamiltonian.exists` -/
theorem exists_isSiteHamiltonian (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M l : ℕ} [NeZero n]
    [NeZero M] (hR : 0 < R) (h : 2 ≤ n * R) (h3 : 3 ≤ n * R) (hm : 0 < m) (e : n * R * m = M)
    (h2 : 2 * m + l = M) {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)} (hb : IsUnitCopies b)
    {K : SpinWords n d →L[ℂ] SpinWords n d} (hK : IsSelfAdjoint K) :
    ∃ S, IsSiteHamiltonian Y Y' hR h e b K S ∧ IsSelfAdjoint S ∧
      ∃ x : Fin (n * R) → StageAlgebra C Y M, S = ∑ j, x j ∧
        ∀ j, x j ∈ stageArc Y Y' h2 ((j.val * m : ℕ) : ZMod M) := by
  let _ := tensorPowExactPairing Y Y' m
  have _ : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  obtain ⟨S, hS, hSs⟩ : ∃ S, IsSiteHamiltonian Y Y' hR h e b K S ∧ IsSelfAdjoint S := by
    subst e
    obtain ⟨S, hs, hblk⟩ := exists_clockHamiltonian_family Y Y' hb h (programOnData_energy hR hK).1
    refine ⟨(stageEquiv Y _).symm S, isSiteHamiltonian_iff_of_rfl.2 fun p f ↦ ?_, ?_⟩
    swap
    · refine EquivLike.injective (stageEquiv Y (n * R * m)) ((map_star (stageEquiv Y (n * R * m)) _).trans ?_)
      rw [StarAlgEquiv.apply_symm_apply]
      exact hs
    rw [StarAlgEquiv.apply_symm_apply]
    exact hblk p f
  have h1 : 1 * m + (M - 1 * m) = M := by
    have : m ≤ n * R * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hi (j : Fin (n * R)) : ((j.val * m : ℕ) : ZMod M) = (((j.val : ℤ) * m : ℤ) : ZMod M) := by push_cast; rfl
  choose x₁ hx₁ hb₁ using fun j : Fin (n * R) ↦ exists_siteGate Y Y' e
    (show 1 + (n * R - 1) = n * R by omega) rfl h1 (j.val : ℤ) _ (hi j) (clockSiteTerm b (programOnData hR K) j)
  choose x₂ hx₂ hb₂ using fun j : Fin (n * R) ↦ exists_siteGate Y Y' e
    (show 2 + (n * R - 2) = n * R by omega) rfl h2 (j.val : ℤ) _ (hi j) (clockBondTerm b)
  refine ⟨S, hS, hSs, fun j ↦ x₁ j + x₂ j, hS.unique fun p ↦ ?_, fun j ↦ add_mem ?_ (hx₂ j)⟩
  · let W := siteRegroup p.obj.obj p.dual Y m (n * R) e
    let B : StageAlgebra C Y M →ₗ[ℂ] (RingSpace p.obj.obj p.dual Y M →L[ℂ] RingSpace p.obj.obj p.dual Y M) :=
      { toFun := fun x ↦ block ((stageEquiv Y M x : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p
        map_add' := fun x y ↦ by rw [map_add]; exact block_add _ _ p p
        map_smul' := fun c x ↦ by rw [map_smul]; exact block_smul _ _ _ c }
    change B (∑ j, (x₁ j + x₂ j)) ∘L W = W ∘L _
    have hj (j) : B (x₁ j + x₂ j) ∘L W = W ∘L
        (ringOp p.dual (arcOp p.obj.obj (tensorPow Y m) (dualPow Y' m) (show 1 + (n * R - 1) = n * R by omega)
            (j.val : ℤ) (clockSiteTerm b (programOnData hR K) j)) +
          ringOp p.dual (arcOp p.obj.obj (tensorPow Y m) (dualPow Y' m) (show 2 + (n * R - 2) = n * R by omega)
            (j.val : ℤ) (clockBondTerm b))) := by
      rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      exact congrArg₂ (· + ·) (hb₁ j p) (hb₂ j p)
    rw [map_sum, ContinuousLinearMap.finsetSum_comp, Finset.sum_congr rfl fun j _ ↦ hj j,
      ← ContinuousLinearMap.comp_finsetSum]
    rfl
  · have hlt : 2 * m < M := by
      rw [← e]; exact Nat.mul_lt_mul_of_pos_right (by omega) hm
    refine stageArc_mono Y Y' h1 h2 _ _ hlt ?_ (hx₁ j)
    intro i hi
    obtain ⟨c, hc, hci⟩ := mem_cyclicArc.1 hi
    exact mem_cyclicArc.2 ⟨c, by omega, hci⟩

/-- The heats of the Hamiltonians at all punctures together are bounded by `exp (t ε)` for large rings.
`module: site-clock-hamiltonian.bound` -/
theorem exists_norm_exp_siteHamiltonian_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n R d M : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 0 < R) (_ : 2 ≤ R) (h : 2 ≤ n * R) (e : n * R * m = M) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)) (_ : IsUnitCopies b)
      (K : SpinWords n d →L[ℂ] SpinWords n d) (_ : 0 ≤ K) (_ : ‖K‖ < (n * R : ℕ))
      (S : StageAlgebra C Y M) (_ : IsSelfAdjoint S) (_ : IsSiteHamiltonian Y Y' hR h e b K S) (t : ℝ) (_ : 0 ≤ t),
      ‖NormedSpace.exp ((-t : ℂ) • S)‖ ≤ Real.exp (t * ε) := by
  obtain ⟨N₀, hN₀⟩ := exists_norm_exp_clockHamiltonian_family_le (C := C) (c₀ := 0) hε
  refine ⟨N₀, ?_⟩
  intro Y Y' _ _ m n R d M _ _ hn hR hR2 h e hN hd b hb K hK hKN S hS hSH t ht
  subst e
  have h0 : -(0 : ℝ) • (1 : SpinWords n d →L[ℂ] SpinWords n d) ≤ K := by
    refine Eq.trans_le ?_ hK
    ext1 x
    exact (congrArg (· • x) neg_zero).trans (zero_smul ℝ x)
  have h1 := hN₀ Y Y' hn hR2 h hN hd b hb K (.of_nonneg hK) hKN h0 (stageEquiv Y _ S)
    ((map_star (stageEquiv Y _) S).symm.trans (congrArg _ hS))
    (isSiteHamiltonian_iff_of_rfl.1 hSH) t ht
  rw [zero_add] at h1
  refine Eq.trans_le ?_ h1
  let _ : NormedAlgebra ℚ (StageAlgebra C Y (n * R * m)) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (naturalFamilyAlgebra C Y (n * R * m)) := .restrictScalars ℚ ℂ _
  have hcont : Continuous (stageEquiv Y (n * R * m)) :=
    (AddMonoidHomClass.isometry_of_norm _ (norm_stageEquiv Y (n * R * m))).continuous
  rw [← norm_stageEquiv, NormedSpace.map_exp (stageEquiv Y (n * R * m)) hcont, map_smul]

end
end CategoryTheory.Center

/-! ## Module `lattice-ring-heat` -/

namespace CftAnyons

/-- Transport of the heat estimate along a unitary. -/
theorem traceNorm_transport {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {W : E →L[ℂ] F}
    (h1 : adjoint W ∘L W = 1) (h2 : W ∘L adjoint W = 1) {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : B ∘L W = W ∘L A) (D : K →L[ℂ] E) (Z : K →L[ℂ] K) (t : ℝ) :
    traceNorm (NormedSpace.exp (-t • B) - (W ∘L D) ∘L Z ∘L adjoint (W ∘L D)) ≤
      traceNorm (NormedSpace.exp (-t • A) - D ∘L Z ∘L adjoint D) := by
  have hWn : ‖W‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self W).2 h1 x, one_mul]
  have he : NormedSpace.exp (-t • B) ∘L W = W ∘L NormedSpace.exp (-t • A) := by
    apply exp_comp_eq_comp_exp
    ext1 x
    have := DFunLike.congr_fun h x
    change -t • B (W x) = W (-t • A x)
    rw [map_smul_of_tower]
    exact congrArg (-t • ·) this
  have hkey : NormedSpace.exp (-t • B) - (W ∘L D) ∘L Z ∘L adjoint (W ∘L D) =
      W ∘L (NormedSpace.exp (-t • A) - D ∘L Z ∘L adjoint D) ∘L adjoint W := by
    have h3 : NormedSpace.exp (-t • B) = W ∘L NormedSpace.exp (-t • A) ∘L adjoint W := by
      calc _ = NormedSpace.exp (-t • B) ∘L (W ∘L adjoint W) := by rw [h2]; rfl
        _ = (NormedSpace.exp (-t • B) ∘L W) ∘L adjoint W := rfl
        _ = _ := by rw [he]; rfl
    rw [h3, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.adjoint_comp]
    rfl
  rw [hkey]
  refine (traceNorm_comp_comp_le _ _ _).trans ?_
  have h3 : ‖adjoint W‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map W).trans_le hWn
  have h0 := traceNorm_nonneg (NormedSpace.exp (-t • A) - D ∘L Z ∘L adjoint D)
  calc ‖W‖ * traceNorm (NormedSpace.exp (-t • A) - D ∘L Z ∘L adjoint D) * ‖adjoint W‖ ≤
        1 * traceNorm (NormedSpace.exp (-t • A) - D ∘L Z ∘L adjoint D) * 1 := by gcongr
    _ = _ := by ring

theorem pow_comp_of_comp_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {W : E →L[ℂ] F} {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : B ∘L W = W ∘L A) (n : ℕ) : (B ^ n) ∘L W = W ∘L (A ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc (B ^ (n + 1)) ∘L W = (B ^ n) ∘L (B ∘L W) := by rw [pow_succ]; rfl
      _ = ((B ^ n) ∘L W) ∘L A := by rw [h]; rfl
      _ = _ := by rw [ih, pow_succ]; rfl

/-- Transport of the real time estimate along an isometry and an encoding. -/
theorem norm_evolution_transport {E F K H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {W : E →L[ℂ] F}
    (h1 : adjoint W ∘L W = 1) {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : B ∘L W = W ∘L A) (D : K →L[ℂ] E) {Z : K →L[ℂ] K} {z : ℂ} {T : H →L[ℂ] K} (hT : ‖T‖ ≤ 1)
    {V : H →L[ℂ] H} (hV : NormedSpace.exp (z • Z) ∘L T = T ∘L V) :
    ‖NormedSpace.exp (z • B) ∘L ((W ∘L D) ∘L T) - ((W ∘L D) ∘L T) ∘L V‖ ≤
      ‖NormedSpace.exp (z • A) ∘L D - D ∘L NormedSpace.exp (z • Z)‖ := by
  have hWn : ‖W‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self W).2 h1 x, one_mul]
  have he : NormedSpace.exp (z • B) ∘L W = W ∘L NormedSpace.exp (z • A) := by
    apply exp_comp_eq_comp_exp
    rw [ContinuousLinearMap.smul_comp, h, ContinuousLinearMap.comp_smul]
  have hkey : NormedSpace.exp (z • B) ∘L ((W ∘L D) ∘L T) - ((W ∘L D) ∘L T) ∘L V =
      W ∘L (NormedSpace.exp (z • A) ∘L D - D ∘L NormedSpace.exp (z • Z)) ∘L T := by
    have h2 : ((W ∘L D) ∘L T) ∘L V = (W ∘L D) ∘L NormedSpace.exp (z • Z) ∘L T := by rw [hV]; rfl
    have h3 : NormedSpace.exp (z • B) ∘L ((W ∘L D) ∘L T) = (W ∘L NormedSpace.exp (z • A)) ∘L D ∘L T := by
      rw [← he]; rfl
    rw [h2, h3, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rfl
  rw [hkey]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hWn).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)

theorem FiniteSpinTower.norm_T_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) :
    ‖T.T k‖ ≤ 1 := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self (T.T k)
  rw [T.adjoint_comp_T] at h
  nlinarith [norm_nonneg (T.T k), (T.isStarProjection k).norm_le]

theorem exp_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : E →L[ℂ] E) (t δ : ℝ) : NormedSpace.exp ((-t : ℂ) • (S + (δ : ℂ) • (1 : E →L[ℂ] E))) =
      ((Real.exp (-t * δ) : ℝ) : ℂ) • NormedSpace.exp (-t • S) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hc : Commute ((-t : ℂ) • S) (((-t * δ : ℝ) : ℂ) • (1 : E →L[ℂ] E)) := (Commute.one_right _).smul_right _
  have e1 : (-t : ℂ) • (S + (δ : ℂ) • (1 : E →L[ℂ] E)) = (-t : ℂ) • S + ((-t * δ : ℝ) : ℂ) • (1 : E →L[ℂ] E) := by
    rw [smul_add, smul_smul]; push_cast; rfl
  have e2 : NormedSpace.exp (((-t * δ : ℝ) : ℂ) • (1 : E →L[ℂ] E)) =
      ((Real.exp (-t * δ) : ℝ) : ℂ) • (1 : E →L[ℂ] E) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [e1, NormedSpace.exp_add_of_commute hc, e2, mul_smul_comm, mul_one, exp_real_smul]

end CftAnyons

namespace CategoryTheory.Center
section
open CftAnyons.UnitChart
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The neutral component of the Hamiltonian is the clock Hamiltonian of the neutral ring of blocks. -/
theorem IsSiteHamiltonian.neutral {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ} [NeZero n]
    {hR : 0 < R} {h : 2 ≤ n * R} {e : n * R * m = M} {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)}
    {K : SpinWords n d →L[ℂ] SpinWords n d} {S : StageAlgebra C Y M} (hS : IsSiteHamiltonian Y Y' hR h e b K S) :
    letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    letI := tensorPowExactPairing Y Y' m
    (stageProjection Y M S : RingSpace (𝟙_ (Center C)) (𝟙_ C) Y M →L[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) Y M) ∘L
        siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) e =
      siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) e ∘L
        clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) (tensorPow Y m) (dualPow Y' m) b h (programOnData hR K) := by
  rw [stageProjection_apply]
  exact hS Puncture.unit

/-- One shift per stage, tending to zero, makes the heats of the Hamiltonians of a tower contractions at all
punctures together. `module: lattice-ring-heat.shift` -/
theorem exists_siteShift (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (hn : 2 ≤ T.n 0) {R m : ℕ → ℕ} (hR0 : ∀ k, 0 < R k) (hR : ∀ k, 2 ≤ R k) (hN : ∀ k, 2 ≤ T.n k * R k)
    (hsize : ∀ k, T.d k ^ T.n k ≤ T.n k * R k) (henergy : ∀ k, T.c k < (T.n k * R k : ℕ))
    {b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y (m k))} (hb : ∀ k, IsUnitCopies (b k))
    (S : ∀ k, StageAlgebra C Y (T.n k * (R k * m k))) (hSs : ∀ k, IsSelfAdjoint (S k))
    (hS : ∀ k, IsSiteHamiltonian Y Y' (hR0 k) (hN k) (Nat.mul_assoc _ _ _) (b k) (T.K k) (S k)) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ k (t : ℝ), 0 ≤ t → ‖NormedSpace.exp ((-t : ℂ) • (S k + (δ k : ℂ) • (1 : StageAlgebra C Y _)))‖ ≤ 1 := by
  have hn' (k : ℕ) : k + 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  refine exists_shift S fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_norm_exp_siteHamiltonian_le (C := C) hε
  filter_upwards [eventually_ge_atTop N₀] with k hk t ht
  have : NeZero (T.d k) := ⟨(T.d_pos k).ne'⟩
  have h1 : T.n k ≤ T.n k * R k := Nat.le_mul_of_pos_right _ (hR0 k)
  exact hN₀ Y Y' (by have := hn' k; omega) (hR0 k) (hR k) (hN k) (Nat.mul_assoc _ _ _)
    (by have := hn' k; omega) (hsize k) (b k) (hb k) (T.K k) (T.K_nonneg k)
    ((T.norm_K_le k).trans_lt (henergy k)) (S k) (hSs k) (hS k) t ht

/-- The heat of the shifted Hamiltonian on the neutral rings converges in trace norm to the heat of the net,
carried by the comparison maps `siteCode (b k) ∘L T.T k`. `module: lattice-ring-heat.heat` -/
theorem tendsto_siteHeat (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (hX : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤)
    (hn : 2 ≤ T.n 0) {R m : ℕ → ℕ} (hR0 : ∀ k, 0 < R k) (hR : ∀ k, 2 ≤ R k) (hN : ∀ k, 2 ≤ T.n k * R k)
    (hsize : ∀ k, T.d k ^ T.n k ≤ T.n k * R k) (henergy : ∀ k, T.c k < (T.n k * R k : ℕ))
    (L : ℝ) (hlog : ∀ k, (m k : ℝ) ≤ L * (1 + Real.log (T.n k * R k : ℕ)))
    {b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y (m k))} (hb : ∀ k, IsUnitCopies (b k))
    (S : ∀ k, StageAlgebra C Y (T.n k * (R k * m k)))
    (hS : ∀ k, IsSiteHamiltonian Y Y' (hR0 k) (hN k) (Nat.mul_assoc _ _ _) (b k) (T.K k) (S k))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ extendedTraceNorm (NormedSpace.exp ((-t : ℂ) • (stageProjection Y _ (S k) + (δ k : ℂ) • 1)) -
      (siteCode (b k) ∘L T.T k) ∘L (X ^ t) ∘L adjoint (siteCode (b k) ∘L T.T k))) atTop (𝓝 0) := by
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have _ : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  let _ (k) := tensorPowExactPairing Y Y' (m k)
  have _ (k) : IsStandard (tensorPow Y (m k)) (dualPow Y' (m k)) := isStandard_tensorPowExactPairing Y Y' (m k)
  have hG := tendsto_traceNorm_exp_clockHamiltonian T hn hR hN hsize
    (fun k ↦ (T.norm_K_le k).trans_lt (henergy k)) Y L hlog (fun k ↦ dualPow Y' (m k)) b hb ht (hX _ (half_pos ht))
  have hG' : Tendsto (fun k ↦ traceNorm (NormedSpace.exp (-t • stageProjection Y _ (S k)) -
      siteCode (b k) ∘L NormedSpace.exp (-t • T.K k) ∘L adjoint (siteCode (b k)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ traceNorm_nonneg _) (fun k ↦ ?_) hG
    have hW := siteRegroup_unitary (𝟙_ (Center C)) (𝟙_ C) Y (m k) (T.n k * R k) (Nat.mul_assoc _ _ _)
    have := traceNorm_transport hW.1 hW.2 (hS k).neutral (idleComparison (tensorPow Y (m k)) (hR0 k) (b k))
      (NormedSpace.exp (-t • T.K k)) t
    rw [siteRegroup_comp_idleComparison Y (hR0 k) (hb k)] at this
    exact this
  have hc : Tendsto (fun k ↦ Real.exp (-t * δ k)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp (hδ.const_mul (-t))
    simpa [Function.comp_def] using this
  have := T.tendsto_heat (fun k ↦ siteCode (b k)) (fun k ↦ siteCode_isometry (hR0 k) (hb k)) _ ht (hX t ht) hG' _ hc
  refine this.congr fun k ↦ ?_
  rw [exp_shift]

/-- One rotation of the ring of blocks is `m` rotations of the ring of sites. -/
theorem siteRotation_comp_siteRegroup (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (m N : ℕ) {M : ℕ} (e : N * m = M) :
    letI := tensorPowExactPairing Y Y' m
    (ringOp a' (ringRotation z Y Y' M).toLinearMap ^ m) ∘L siteRegroup z a' Y m N e =
      siteRegroup z a' Y m N e ∘L ringOp a' (ringRotation z (tensorPow Y m) (dualPow Y' m) N).toLinearMap := by
  subst e
  have h3 (g : z.1 ⟶ tensorPow (tensorPow Y m) N) :
      siteRegroup z a' Y m N rfl g = (g ≫ (blockPowerIso Y m N).hom : z.1 ⟶ tensorPow Y (N * m)) :=
    (siteRegroup_apply _ _ Y m N rfl g).trans (by rw [eqToHom_refl, Category.comp_id])
  rw [← ringOp_toLinearMap_pow]
  ext1 f
  exact (congrArg _ (h3 f)).trans ((ringRotation_comp_blockPowerIso z hz Y Y' m N f).symm.trans (h3 _).symm)

/-- Real times: on the comparison maps the ring evolves as the net, uniformly on bounded times.
`module: lattice-ring-heat.evolution` -/
theorem tendsto_siteEvolution (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (hn : 2 ≤ T.n 0) {R m : ℕ → ℕ} (hR0 : ∀ k, 0 < R k) (hR : ∀ k, 2 ≤ R k) (hN : ∀ k, 2 ≤ T.n k * R k)
    (hsize : ∀ k, T.d k ^ T.n k ≤ T.n k * R k) (henergy : ∀ k, T.c k < (T.n k * R k : ℕ))
    {b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y (m k))} (hb : ∀ k, IsUnitCopies (b k))
    (S : ∀ k, StageAlgebra C Y (T.n k * (R k * m k)))
    (hS : ∀ k, IsSiteHamiltonian Y Y' (hR0 k) (hN k) (Nat.mul_assoc _ _ _) (b k) (T.K k) (S k))
    (T₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ T₀ →
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • stageProjection Y _ (S k)) ∘L (siteCode (b k) ∘L T.T k) -
        (siteCode (b k) ∘L T.T k) ∘L stripUnitary X t‖ ≤ ε := by
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have _ : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  let _ (k) := tensorPowExactPairing Y Y' (m k)
  have _ (k) : IsStandard (tensorPow Y (m k)) (dualPow Y' (m k)) := isStandard_tensorPowExactPairing Y Y' (m k)
  have hn' (k : ℕ) : k + 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  obtain ⟨N₀, hN₀⟩ := exists_norm_exp_clockHamiltonian_comp_sub_le (C := C) (T₀ := T₀) hε
  filter_upwards [eventually_ge_atTop N₀] with k hk t ht
  have : NeZero (T.d k) := ⟨(T.d_pos k).ne'⟩
  have h1 : T.n k ≤ T.n k * R k := Nat.le_mul_of_pos_right _ (hR0 k)
  have h := hN₀ (tensorPow Y (m k)) (dualPow Y' (m k)) (by have := hn' k; omega) (hR k) (hN k)
    (by have := hn' k; omega) (hsize k) (b k) (hb k) (T.K k) (.of_nonneg (T.K_nonneg k))
    ((T.norm_K_le k).trans_lt (henergy k)) t ht
  have hW := siteRegroup_unitary (𝟙_ (Center C)) (𝟙_ C) Y (m k) (T.n k * R k) (Nat.mul_assoc _ _ _)
  have h2 := norm_evolution_transport hW.1 (hS k).neutral (idleComparison (tensorPow Y (m k)) (hR0 k) (b k))
    (T.norm_T_le k) (T.exp_K_comp_T k t)
  rw [siteRegroup_comp_idleComparison Y (hR0 k) (hb k)] at h2
  exact h2.trans h

/-- The rotation of the ring of sites by one group is unitary and acts on the comparison maps as the rotation
of the net through `1 / n`. `module: lattice-ring-heat.rotation` -/
theorem siteRotation_comp_siteCode (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    {k R m : ℕ} (hR : 0 < R) {b : Letter (T.n k) R (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y m)}
    (hb : IsUnitCopies b) :
    let U : NeutralRing C Y (T.n k * (R * m)) →L[ℂ] NeutralRing C Y (T.n k * (R * m)) :=
      ringOp Puncture.unit.dual (ringRotation Puncture.unit.obj.obj Y Y' (T.n k * (R * m))).toLinearMap ^ (R * m)
    U ∈ unitary (NeutralRing C Y (T.n k * (R * m)) →L[ℂ] NeutralRing C Y (T.n k * (R * m))) ∧
      U ∘L (siteCode b ∘L T.T k) = (siteCode b ∘L T.T k) ∘L (Rot (1 / T.n k) : H →L[ℂ] H) := by
  intro U
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have _ : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  let _ := tensorPowExactPairing Y Y' m
  have _ : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  have hz : (𝟙_ (Center C)).2.IsUnitary := (Puncture.unit (C := C)).obj.property
  refine ⟨pow_mem (ringOp_ringRotation_mem_unitary (Puncture.unit (C := C)).obj.obj
    (Puncture.unit (C := C)).obj.property Puncture.unit.dual Y Y' _) _, ?_⟩
  let W := siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (T.n k * R) (Nat.mul_assoc _ _ _)
  let D := idleComparison (tensorPow Y m) hR b
  let Us := ringOp (𝟙_ C) (ringRotation (𝟙_ (Center C)) Y Y' (T.n k * (R * m))).toLinearMap
  let Ub := ringOp (𝟙_ C) (ringRotation (𝟙_ (Center C)) (tensorPow Y m) (dualPow Y' m) (T.n k * R)).toLinearMap
  have h1 : (Us ^ m) ∘L W = W ∘L Ub := siteRotation_comp_siteRegroup _ hz (𝟙_ C) Y Y' m (T.n k * R) _
  have h2 : (Us ^ (R * m)) ∘L W = W ∘L (Ub ^ R) := by
    refine (congrArg (fun j ↦ (Us ^ j) ∘L W) (Nat.mul_comm R m)).trans ?_
    rw [pow_mul]
    exact pow_comp_of_comp_eq h1 R
  have h3 : (Ub ^ R) ∘L D = D ∘L T.shift k := (idleComparison_rotation (tensorPow Y m) (dualPow Y' m) hR hb (T.isBinShift k)).2
  have hWD : W ∘L D = siteCode b := siteRegroup_comp_idleComparison Y hR hb
  have h4 : (Us ^ (R * m)) ∘L ((W ∘L D) ∘L T.T k) = ((W ∘L D) ∘L T.T k) ∘L (Rot (1 / T.n k) : H →L[ℂ] H) := by
    calc _ = ((Us ^ (R * m)) ∘L W) ∘L D ∘L T.T k := rfl
      _ = W ∘L ((Ub ^ R) ∘L D) ∘L T.T k := by rw [h2]; rfl
      _ = (W ∘L D) ∘L (T.shift k ∘L T.T k) := by rw [h3]; rfl
      _ = _ := by rw [T.shift_comp_T]; rfl
  rw [hWD] at h4
  exact h4

end
end CategoryTheory.Center

/-! ## Module `lattice-schedule` -/

namespace CategoryTheory.Center
section
open CftAnyons.UnitChart
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The numbers of L41 §3 along a sequence of rings of `n k` groups with `d k` letters and energies `c k`:
`R k` blocks for each group, `m k` sites for each block, and unit copies in a block.
`db: lattice-schedule` (proposed) -/
structure LatticeSchedule (Y : C) (n d : ℕ → ℕ) (c : ℕ → ℝ) where
  R : ℕ → ℕ
  m : ℕ → ℕ
  two_le_R : ∀ k, 2 ≤ R k
  m_pos : ∀ k, 0 < m k
  card_le : ∀ k, d k ^ n k ≤ n k * R k
  energy_lt : ∀ k, c k < (n k * R k : ℕ)
  R_dvd : ∀ k, R k ∣ R (k + 1)
  size_lt : ∀ k, m k * R k < 2 * m (k + 1) * R (k + 1)
  L : ℝ
  L_pos : 0 < L
  m_le : ∀ k, (m k : ℝ) ≤ L * (1 + Real.log (n k * R k : ℕ))
  copies : ∀ k, Letter (n k) (R k) (Fin (d k)) → (𝟙_ C ⟶ tensorPow Y (m k))
  isUnitCopies : ∀ k, IsUnitCopies (copies k)

/-- A unit site has a schedule for every sequence of rings. `module: lattice-schedule.exists` -/
theorem UnitSite.nonempty_latticeSchedule (u : UnitSite C) (n d : ℕ → ℕ) (hn : ∀ k, 2 ≤ n k) (c : ℕ → ℝ) :
    Nonempty (LatticeSchedule u.obj.1 n d c) := by
  obtain ⟨R, m, L, hL, h, hb⟩ := u.exists_schedule n d hn c
  choose b hb using hb
  exact ⟨⟨R, m, fun k ↦ (h k).1, fun k ↦ (h k).2.2.2.1, fun k ↦ (h k).2.1, fun k ↦ (h k).2.2.1,
    fun k ↦ (h k).2.2.2.2.2.1, fun k ↦ (h k).2.2.2.2.2.2, L, hL, fun k ↦ (h k).2.2.2.2.1, b, hb⟩⟩

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
/-- The conditions of `refinement-step.step` hold along a schedule: `t ≤ 2 s` for the sites of a group and
`R ∣ 2 R'`. `module: lattice-schedule.step` -/
theorem LatticeSchedule.step {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c) (k : ℕ) :
    W.R k * W.m k ≤ 2 * (W.R (k + 1) * W.m (k + 1)) ∧ W.R k ∣ 2 * W.R (k + 1) :=
  ⟨by linarith [W.size_lt k, mul_comm (W.R k) (W.m k), mul_comm (W.R (k + 1)) (W.m (k + 1))],
    (W.R_dvd k).mul_left 2⟩

end
end CategoryTheory.Center

/-! ## Module `lattice-vector-tower` -/

namespace CategoryTheory.Center
section
open CftAnyons.UnitChart
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
theorem LatticeSchedule.two_le {Y : C} {n d : ℕ → ℕ} {c : ℕ → ℝ} (W : LatticeSchedule Y n d c) (k : ℕ)
    [NeZero (n k)] : 2 ≤ n k * W.R k :=
  (W.two_le_R k).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (n k)))

/-- A representation of a C⋆-algebra carries exponentials to exponentials and does not increase norms. -/
theorem map_exp_shift {𝔄 E : Type*} [CStarAlgebra 𝔄] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) (S : 𝔄) (δ t : ℝ) :
    ‖NormedSpace.exp ((-t : ℂ) • (φ S + (δ : ℂ) • (1 : E →L[ℂ] E)))‖ ≤
      ‖NormedSpace.exp ((-t : ℂ) • (S + (δ : ℂ) • (1 : 𝔄)))‖ := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hb (x : 𝔄) : ‖φ x‖ ≤ ‖x‖ := NonUnitalStarAlgHom.norm_apply_le φ x
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x ↦ (hb x).trans_eq (one_mul _).symm
  have h := NormedSpace.map_exp φ hc ((-t : ℂ) • (S + (δ : ℂ) • (1 : 𝔄)))
  rw [map_smul, map_add, map_smul, map_one] at h
  rw [← h]
  exact hb _

/-- The lattice vector tower of L41 §4 with everything L42 §1 takes from it. For a finite spin tower with at
least two bins, a site in the unitary centre with a standard dual and a central vacancy, and a schedule there are
* a stage tower on the neutral rings with `Λ k = C_k T_k` and the observable tower of the stage algebras, whose
  representations are surjective;
* a local structure given by the arcs of note 3 of L41, which represents the net;
* the self-adjoint site Hamiltonians, which `site-clock-hamiltonian` writes as sums of terms on two neighbouring
  blocks, and shifts `δ k → 0` after which the heats at
  all punctures together are contractions, and on the neutral rings positive injective contractions that converge
  in trace norm to the heat of the net at every positive time;
* convergence of the real time evolution, uniformly on bounded times.
`module: lattice-vector-tower.tower` -/
theorem exists_latticeVectorTower (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (hn : 2 ≤ T.n 0) (hX : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤)
    (W : LatticeSchedule D.obj.1 T.n T.d T.c) :
    ∃ (S : StageTower (fun k ↦ NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k))) H)
      (α : ∀ k, StageAlgebra C D.obj.1 (T.n k * (W.R k * W.m k)) →⋆ₐ[ℂ]
        StageAlgebra C D.obj.1 (T.n (k + 1) * (W.R (k + 1) * W.m (k + 1))))
      (hα : ∀ k, Function.Injective (α k))
      (hV : ∀ k a, stageProjection D.obj.1 _ (α k a) ∘L (S.V k).toContinuousLinearMap =
        (S.V k).toContinuousLinearMap ∘L stageProjection D.obj.1 _ a)
      (L : (stageObservables S α hα hV).Local)
      (h : ∀ k, StageAlgebra C D.obj.1 (T.n k * (W.R k * W.m k))) (δ : ℕ → ℝ),
      (∀ k, S.Λ k = siteCode (W.copies k) ∘L T.T k) ∧
      (∀ k, Function.Surjective ((stageObservables S α hα hV).π k)) ∧
      (∀ k I, haveI : NeZero (T.n k * (W.R k * W.m k)) := ⟨(Nat.mul_pos (NeZero.pos (T.n k))
          (Nat.mul_pos (two_pos.trans_le (W.two_le_R k)) (W.m_pos k))).ne'⟩
        L.arc k I = latticeArc D.obj.1 D'.obj.1 (T.n k * (W.R k * W.m k)) I) ∧
      L.Represents A ∧
      (∀ k, IsSelfAdjoint (h k)) ∧
      (∀ k, IsSiteHamiltonian D.obj.1 D'.obj.1 (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
        (Nat.mul_assoc _ _ _) (W.copies k) (T.K k) (h k)) ∧
      (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ k (t : ℝ), 0 ≤ t → ‖NormedSpace.exp ((-t : ℂ) • (h k + (δ k : ℂ) • (1 : StageAlgebra C D.obj.1 _)))‖ ≤ 1) ∧
      (∀ k (t : ℝ), 0 ≤ t →
        let G : NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k)) →L[ℂ] NeutralRing C D.obj.1 _ :=
          NormedSpace.exp ((-t : ℂ) • (stageProjection D.obj.1 _ (h k) + (δ k : ℂ) • 1))
        0 ≤ G ∧ G ≤ 1 ∧ Function.Injective G) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm
        (NormedSpace.exp ((-t : ℂ) • (stageProjection D.obj.1 _ (h k) + (δ k : ℂ) • 1)) -
          S.Λ k ∘L (X ^ t) ∘L adjoint (S.Λ k))) atTop (𝓝 0)) ∧
      ∀ (T₀ ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ T₀ →
        ‖NormedSpace.exp (((t : ℂ) * Complex.I) • stageProjection D.obj.1 _ (h k)) ∘L S.Λ k -
          S.Λ k ∘L stripUnitary X t‖ ≤ ε := by
  have hR0 (k) : 0 < W.R k := two_pos.trans_le (W.two_le_R k)
  have _ (k) : NeZero (W.R k) := ⟨(hR0 k).ne'⟩
  have _ (k) : NeZero (W.m k) := ⟨(W.m_pos k).ne'⟩
  have hn' (k : ℕ) : k + 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  obtain ⟨S, α, hα, hV, hΛ, -, L, hL⟩ :=
    exists_latticeStageTower D D' hD i hi T W.R W.m W.R_dvd W.size_lt W.copies W.isUnitCopies
  have h3 (k) : 3 ≤ T.n k * W.R k := (by omega : 3 ≤ 2 * 2).trans
    (Nat.mul_le_mul ((Nat.le_add_left 2 k).trans (hn' k)) (W.two_le_R k))
  have hM (k) : 2 * W.m k + (T.n k * (W.R k * W.m k) - 2 * W.m k) = T.n k * (W.R k * W.m k) := by
    have := Nat.mul_le_mul_right (W.m k) (W.two_le k)
    rw [Nat.mul_assoc] at this
    omega
  choose h hh hs _ using fun k ↦ exists_isSiteHamiltonian D.obj.1 D'.obj.1 (hR0 k) (W.two_le k) (h3 k) (W.m_pos k)
    (Nat.mul_assoc (T.n k) (W.R k) (W.m k)) (hM k) (W.isUnitCopies k) (K := T.K k) (.of_nonneg (T.K_nonneg k))
  obtain ⟨δ, hδ0, hδ, hδ1⟩ := exists_siteShift D.obj.1 D'.obj.1 T hn hR0 W.two_le_R (fun k ↦ W.two_le k) W.card_le
    W.energy_lt W.isUnitCopies h hs hh
  refine ⟨S, α, hα, hV, L, h, δ, hΛ, fun k ↦ stageProjection_surjective _ _, hL,
    represents_latticeArc _ _ T W.isUnitCopies S α hα hV hΛ L hL, hs, hh, hδ0, hδ, hδ1, fun k t ht ↦ ?_,
    fun t ht ↦ ?_, fun T₀ ε hε ↦ ?_⟩
  · intro G
    refine exp_heat_facts ?_ ((map_exp_shift (stageProjection D.obj.1 _) (h k) (δ k) t).trans (hδ1 k t ht))
    have h1 : IsSelfAdjoint (stageProjection D.obj.1 _ (h k)) := (hs k).map _
    have h2 := h1.add (IsSelfAdjoint.smul (R := ℂ) (Complex.conj_ofReal (δ k))
      (IsSelfAdjoint.one (NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k)) →L[ℂ] _)))
    exact IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) h2
  · refine (tendsto_siteHeat D.obj.1 D'.obj.1 T hX hn hR0 W.two_le_R (fun k ↦ W.two_le k) W.card_le W.energy_lt
      W.L W.m_le W.isUnitCopies h hh hδ ht).congr fun k ↦ ?_
    rw [hΛ k]
  · filter_upwards [tendsto_siteEvolution D.obj.1 D'.obj.1 T hn hR0 W.two_le_R (fun k ↦ W.two_le k) W.card_le
      W.energy_lt W.isUnitCopies h hh T₀ hε] with k hk t ht
    rw [hΛ k]
    exact hk t ht

end
end CategoryTheory.Center

/-! ## Example: the hypotheses of the tower theorems hold together (no `sorry`)

The tower is the example of `Defs/FiniteSpinTower.lean` with `2 ^ (k + 1)` bins instead of `2 ^ k`, because the
schedule needs two bins. The bounds are `depth = 1`, `width = 2`, so the collar is one group per end. -/

namespace CftAnyons.VTExample
open scoped ComplexOrder
open NormedSpace (exp)

instance (k : ℕ) : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩

noncomputable abbrev unitBasis (k : ℕ) := spinWordBasis (2 ^ (k + 1)) 1

noncomputable abbrev unitCode (k : ℕ) : ℂ →L[ℂ] SpinWords (2 ^ (k + 1)) 1 :=
  toSpanSingleton ℂ (unitBasis k default)

theorem inner_unitBasis (k : ℕ) (u v : ZMod (2 ^ (k + 1)) → Fin 1) :
    ⟪unitBasis k u, unitBasis k v⟫_ℂ = 1 := by
  classical
  rw [orthonormal_iff_ite.mp (unitBasis k).orthonormal, ite_eq_left (Subsingleton.elim u v)]

theorem unitCode_adjoint_comp (k : ℕ) : adjoint (unitCode k) ∘L unitCode k = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, adjoint_toSpanSingleton, toSpanSingleton_apply,
    innerSL_apply_apply, inner_smul_right, inner_unitBasis, mul_one, one_apply_eq_self]

theorem unitCode_comp_adjoint (k : ℕ) : unitCode k ∘L adjoint (unitCode k) = 1 := by
  refine wordBasis_ext (b := unitBasis k) ?_
  intro w
  rw [Subsingleton.elim w default]
  simp only [ContinuousLinearMap.comp_apply, adjoint_toSpanSingleton, innerSL_apply_apply, inner_unitBasis,
    toSpanSingleton_apply, one_smul, one_apply_eq_self]

noncomputable def unitCircuit (k : ℕ) :
    BinCircuit (2 ^ (k + 1)) (2 ^ (k + 1 + 1)) (by rw [pow_succ, mul_comm])
      (unitBasis k) (unitBasis (k + 1)) 1 2 where
  pair := fun _ _ _ ↦ 1
  hasSum_pair := fun _ a a' ↦ by
    classical
    rw [Subsingleton.elim a a']
    simpa using hasSum_fintype (fun _ : Fin 1 × Fin 1 ↦ (1 : ℂ))
  pairOp := unitCode (k + 1) ∘L adjoint (unitCode k)
  inner_pairOp := fun w w' ↦ by
    simp only [ContinuousLinearMap.comp_apply, adjoint_toSpanSingleton, innerSL_apply_apply, inner_unitBasis,
      toSpanSingleton_apply, one_smul, Finset.prod_const_one]
  layers := []
  length_layers_le := by simp
  pairwise_disjoint := by simp

theorem unitCircuit_op_comp_code (k : ℕ) :
    (unitCircuit k).op ∘L unitCode k = unitCode (k + 1) := by
  change (unitCode (k + 1) ∘L adjoint (unitCode k)) ∘L unitCode k = _
  rw [ContinuousLinearMap.comp_assoc, unitCode_adjoint_comp]
  rfl

theorem unitShift (k : ℕ) : IsBinShift (unitBasis k) 1 :=
  fun w ↦ congrArg (unitBasis k) (Subsingleton.elim w _)

noncomputable def unitLift (a : ℂ →L[ℂ] ℂ) (k : ℕ) :
    SpinWords (2 ^ (k + 1)) 1 →L[ℂ] SpinWords (2 ^ (k + 1)) 1 :=
  a 1 • 1

theorem unitLift_supported (J : ProperArc) (a : ℂ →L[ℂ] ℂ) :
    ∀ᶠ k in atTop, ∃ (j : ZMod (2 ^ (k + 1))) (r : ℕ) (hr : 0 < r) (hrn : r < 2 ^ (k + 1)),
      (cellArc (2 ^ (k + 1)) r j hr hrn).CompactlyInside J ∧
        IsBinSupportedOn (unitBasis k) (cyclicArc (2 ^ (k + 1)) r j : Set (ZMod (2 ^ (k + 1))))
          (unitLift a k) := by
  have hn : Tendsto (fun k : ℕ ↦ (2 : ℕ) ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [exists_cellArc_compactlyInside J hn] with k hk
  obtain ⟨j, r, hr, hrn, hJ⟩ := hk
  exact ⟨j, r, hr, hrn, hJ, IsBinSupportedOn.scalar _⟩

theorem norm_unitLift_le (a : ℂ →L[ℂ] ℂ) (k : ℕ) : ‖unitLift a k‖ ≤ ‖a‖ := by
  simpa [unitLift, norm_smul] using a.le_opNorm (1 : ℂ)

theorem unitLift_adjoint (a : ℂ →L[ℂ] ℂ) (k : ℕ) :
    adjoint (unitLift a k) = unitLift (star a) k := by
  have ha : (star a) 1 = star (a 1) := by
    simpa [RCLike.inner_apply, star_eq_adjoint] using (adjoint_inner_right a (1 : ℂ) 1)
  simp [unitLift, ha, ← star_eq_adjoint]

theorem unitLift_comp_code (a : ℂ →L[ℂ] ℂ) (k : ℕ) :
    unitLift a k ∘L unitCode k = unitCode k ∘L a := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : a z = z * a 1 := by
    simpa using a.map_smul z (1 : ℂ)
  simp only [ContinuousLinearMap.comp_apply, unitLift, _root_.smul_apply, one_apply_eq_self, unitCode,
    toSpanSingleton_apply, hz, smul_smul, mul_comm (a 1) z]

theorem unitStripUnitary (t : ℝ) : stripUnitary (1 : ℂ →L[ℂ] ℂ) t = 1 := by
  have h := stripUnitary_comp (1 : ℂ →L[ℂ] ℂ) t (exists_stripUnitary _ _)
  rw [cfc_apply_one] at h
  simpa [one_def] using h

theorem spinExp_smul_zero (k : ℕ) (z : ℂ) :
    exp (z • (0 : SpinWords (2 ^ (k + 1)) 1 →L[ℂ] SpinWords (2 ^ (k + 1)) 1)) = 1 := by
  have hz : z • (0 : SpinWords (2 ^ (k + 1)) 1 →L[ℂ] SpinWords (2 ^ (k + 1)) 1) = 0 := by
    ext1 x
    change z • (0 : SpinWords (2 ^ (k + 1)) 1) = 0
    exact smul_zero z
  rw [hz, NormedSpace.exp_zero]

/-- The one-letter tower of the trivial net of `Defs/FiniteSpinTower.lean`, started at two bins, with depth 1 and width 2. -/
noncomputable def exTower : FiniteSpinTower trivialCircleNet (fun _ ↦ 1) (1 : ℂ →L[ℂ] ℂ) where
  n k := 2 ^ (k + 1)
  n_succ k := by rw [pow_succ, mul_comm]
  d _ := 1
  d_pos _ := one_pos
  P _ := 1
  isStarProjection _ := IsStarProjection.one _
  P_succ_comp _ := rfl
  tendsto_P _ := tendsto_const_nhds
  P_vacuum _ := rfl
  T := unitCode
  adjoint_comp_T := unitCode_adjoint_comp
  shift _ := 1
  isBinShift k := unitShift k
  shift_comp_T _ := rfl
  K _ := 0
  c k := k
  K_nonneg _ := le_rfl
  K_le k := by
    exact nonneg_iff_isPositive.mpr (isPositive_one.smul_of_nonneg (Nat.cast_nonneg k))
  shift_comp_K _ := by simp
  exp_neg_K k t _ := by
    rw [spinExp_smul_zero, CFC.one_rpow]
    change 1 = unitCode k ∘L adjoint (unitCode k) +
      (Real.exp (-(t * k)) : ℂ) • (1 - unitCode k ∘L adjoint (unitCode k))
    rw [unitCode_comp_adjoint, sub_self, smul_zero, add_zero]
  exp_K_comp_T k t := by
    change exp (((t : ℂ) * Complex.I) • (0 : SpinWords (2 ^ (k + 1)) 1 →L[ℂ] SpinWords (2 ^ (k + 1)) 1))
      ∘L unitCode k = _
    rw [spinExp_smul_zero, unitStripUnitary t]
    rfl
  tendsto_complement t ht := by
    have ht' : Tendsto (fun k : ℕ ↦ t * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop ht
    simpa only [Nat.cast_one, one_pow, one_mul, Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ht'
  depth := 1
  width := 2
  circuit := unitCircuit
  summable := by
    change Summable (fun k ↦ ‖(unitCircuit k).op ∘L unitCode k - unitCode (k + 1)‖)
    simp [unitCircuit_op_comp_code]
  lift _ _ _ a := unitLift a
  eventually_isBinSupportedOn _ J _ a := unitLift_supported J a
  norm_lift_le _ _ _ a := norm_unitLift_le a
  adjoint_lift _ _ _ a := unitLift_adjoint a
  tendsto_lift _ _ _ a ξ := by
    simp only [← ContinuousLinearMap.comp_apply, unitLift_comp_code, sub_self, norm_zero, tendsto_const_nhds]


end CftAnyons.VTExample

namespace CategoryTheory.Center
open CftAnyons.UnitChart CftAnyons.VTExample

/-- All hypotheses of `exists_latticeStageTower` hold together, in every unitary fusion category. -/
theorem latticeVectorTower_example (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ (D D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing D.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P) (_ : letI := P; IsCentralPairing D D')
      (i : 𝟙_ (Center C) ⟶ D.obj) (_ : IsCentralVacancy i)
      (T : FiniteSpinTower trivialCircleNet (fun _ ↦ 1) (1 : ℂ →L[ℂ] ℂ)) (R m : ℕ → ℕ)
      (_ : ∀ k, NeZero (R k)) (_ : ∀ k, NeZero (m k))
      (b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow D.obj.1 (m k))),
      (∀ k, R k ∣ R (k + 1)) ∧ (∀ k, m k * R k < 2 * m (k + 1) * R (k + 1)) ∧
      ∀ k, IsUnitCopies (b k) := by
  obtain ⟨u, -⟩ := UnitSite.exists_power_eq_one (C := C)
  obtain ⟨E', P, hP⟩ := hasStandardDuals (C := C) u.obj.1
  let _ := P
  let _ := hP
  obtain ⟨e', he', -, Q, hQ1, hQ2⟩ := HalfBraiding.exists_dual (E := u.obj.1) (E' := E') u.obj.2 u.isUnitary
  obtain ⟨R, m, L, -, h, hb⟩ := u.exists_schedule exTower.n exTower.d
    (fun k ↦ Nat.le_self_pow (Nat.succ_ne_zero k) 2) exTower.c
  choose b hb using hb
  exact ⟨u.unitaryObj, ⟨⟨E', e'⟩, he'⟩, P, hP, ⟨⟨Q.coevaluation.hom, hQ1⟩, ⟨Q.evaluation.hom, hQ2⟩⟩,
    u.vacancy, u.isCentralVacancy, exTower, R, m, fun k ↦ ⟨by have := (h k).1; omega⟩,
    fun k ↦ ⟨(h k).2.2.2.1.ne'⟩, b, fun k ↦ (h k).2.2.2.2.2.1, fun k ↦ (h k).2.2.2.2.2.2, hb⟩

/-- All hypotheses of `exists_latticeVectorTower` hold together, in every unitary fusion category, for a net whose
evolution is not scalar: the plane-wave tower of the library, made ready, with a unit site. -/
theorem latticeVectorTower_example' (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ (D D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing D.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P) (_ : letI := P; IsCentralPairing D D')
      (i : 𝟙_ (Center C) ⟶ D.obj) (_ : IsCentralVacancy i)
      (A : CircleNet (EuclideanSpace ℂ (Fin 2)))
      (Rot : ℝ → unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (T : FiniteSpinTower A Rot X),
      NetDynamics A.vacuum Rot X ∧ (∃ t, ∀ z : ℂ, stripUnitary X t ≠ z • 1) ∧ 2 ≤ T.n 0 ∧
      (∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) ∧ (∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤) ∧
      Nonempty (LatticeSchedule D.obj.1 T.n T.d T.c) := by
  obtain ⟨u, -⟩ := UnitSite.exists_power_eq_one (C := C)
  obtain ⟨E', P, hP⟩ := hasStandardDuals (C := C) u.obj.1
  let _ := P
  let _ := hP
  obtain ⟨e', he', -, Q, hQ1, hQ2⟩ := HalfBraiding.exists_dual (E := u.obj.1) (E' := E') u.obj.2 u.isUnitary
  obtain ⟨A, Rot, X, -, hdyn, -, hns, -, ⟨T₀⟩⟩ := exists_finiteSpinTower_nontrivial
  obtain ⟨T, hn, hc⟩ := T₀.exists_ready
  have hn' (k : ℕ) : 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  exact ⟨u.unitaryObj, ⟨⟨E', e'⟩, he'⟩, P, hP, ⟨⟨Q.coevaluation.hom, hQ1⟩, ⟨Q.evaluation.hom, hQ2⟩⟩,
    u.vacancy, u.isCentralVacancy, A, Rot, X, T, hdyn, hns, hn, hc, hdyn.extendedTraceNorm_rpow_ne_top,
    u.nonempty_latticeSchedule T.n T.d hn' T.c⟩

/-- The outputs fit `tower-heat-limit.tower`: with embeddings that extend each other the shifted heats at time one and
the heat of the net form a heat limit. A check, not an output. -/
example {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y : C} {M : ℕ → ℕ} (S : StageTower (fun k ↦ NeutralRing C Y (M k)) H)
    (j : ∀ k, NeutralRing C Y (M k) →ₗᵢ[ℂ] G) (hj : ∀ k ψ, j (k + 1) (S.V k ψ) = j k ψ)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (hdyn : NetDynamics A.vacuum Rot X)
    (h : ∀ k, StageAlgebra C Y (M k)) (δ : ℕ → ℝ)
    (h1 : ∀ k (t : ℝ), 0 ≤ t →
        let G : NeutralRing C Y (M k) →L[ℂ] NeutralRing C Y _ :=
          NormedSpace.exp ((-t : ℂ) • (stageProjection Y _ (h k) + (δ k : ℂ) • 1))
        0 ≤ G ∧ G ≤ 1 ∧ Function.Injective G)
    (h2 : ∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm
        (NormedSpace.exp ((-t : ℂ) • (stageProjection Y _ (h k) + (δ k : ℂ) • 1)) -
          S.Λ k ∘L (X ^ t) ∘L adjoint (S.Λ k))) atTop (𝓝 0)) :
    ∃ P : HeatLimit atTop (fun k ↦ NeutralRing C Y (M k)) G H, P.limitHeat = X ∧ P.emb = j := by
  obtain ⟨P, -, h3, h4, -⟩ := S.exists_heatLimit j hj _ (fun k ↦ (h1 k 1 zero_le_one).1)
    (fun k ↦ (h1 k 1 zero_le_one).2.1) (fun k ↦ (h1 k 1 zero_le_one).2.2) X hdyn.nonneg hdyn.le_one hdyn.injective
    (by simpa [CFC.rpow_one X hdyn.nonneg] using hdyn.extendedTraceNorm_rpow_ne_top 1 one_pos)
    (by have := h2 1 one_pos; rwa [CFC.rpow_one X hdyn.nonneg] at this)
  exact ⟨P, h3, h4⟩

end CategoryTheory.Center

#print axioms CategoryTheory.Center.exists_latticeCollar
#print axioms CategoryTheory.Center.latticeArc_commute
#print axioms CategoryTheory.Center.latticeArc_le_stageArc
#print axioms CategoryTheory.Center.isUnitCopies_groupCopies
#print axioms CategoryTheory.Center.idleComparison_comp_blockPowerIso
#print axioms CftAnyons.FiniteSpinTower.exists_stageTower
#print axioms CategoryTheory.Center.latticeVectorTower_example
#print axioms CategoryTheory.Center.exists_latticeStageTower

#print axioms CategoryTheory.Center.represents_latticeArc
#print axioms CategoryTheory.Center.exists_siteLift
#print axioms CftAnyons.FiniteSpinTower.exists_ready
#print axioms CategoryTheory.Center.exists_isSiteHamiltonian
#print axioms CategoryTheory.Center.exists_siteShift
#print axioms CategoryTheory.Center.tendsto_siteHeat
#print axioms CategoryTheory.Center.tendsto_siteEvolution
#print axioms CategoryTheory.Center.siteRotation_comp_siteCode
#print axioms CategoryTheory.Center.exists_latticeVectorTower
#print axioms CategoryTheory.Center.latticeVectorTower_example'

/-! # Additions of the independent review -/

namespace CategoryTheory.Center
section
open CftAnyons.UnitChart
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Review: the algebra of a cell arc, also through the seam, is the algebra of its run. -/
theorem review_latticeArc_cellArc (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {r l M : ℕ} [NeZero M]
    (h : r + l = M) (j : ZMod M) (hr : 0 < r) (hrM : r < M) :
    latticeArc Y Y' M (cellArc M r j hr hrM) = stageArc Y Y' h j :=
  le_antisymm (latticeArc_le_stageArc Y Y' h j hr hrM le_rfl) (stageArc_le_latticeArc Y Y' h j hr hrM le_rfl)

/-- Review: the algebra of an arc that contains no run consists of the scalars. -/
theorem review_latticeArc_short (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) [NeZero M]
    {I : ProperArc} (h : ∀ (r : ℕ) (j : ZMod M) (hr : 0 < r) (hrM : r < M), ¬ cellArc M r j hr hrM ≤ I) :
    latticeArc Y Y' M I = ⊥ := by
  refine le_antisymm (StarAlgebra.adjoin_le ?_) bot_le
  rintro a ⟨r, j, hr, hrM, hI, -⟩
  exact (h r j hr hrM hI).elim

/-- Review: the heats of the Hamiltonian without shift, in any C⋆-algebra. -/
theorem review_norm_exp_le {𝔄 : Type*} [CStarAlgebra 𝔄] (a : 𝔄) {δ t : ℝ}
    (h : ‖NormedSpace.exp ((-t : ℂ) • (a + (δ : ℂ) • (1 : 𝔄)))‖ ≤ 1) :
    ‖NormedSpace.exp ((-t : ℂ) • a)‖ ≤ Real.exp (t * δ) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  have hc : Commute ((-t : ℂ) • (a + (δ : ℂ) • (1 : 𝔄))) (((t * δ : ℝ) : ℂ) • (1 : 𝔄)) :=
    (Commute.one_right _).smul_right _
  have e1 : (-t : ℂ) • a = (-t : ℂ) • (a + (δ : ℂ) • (1 : 𝔄)) + ((t * δ : ℝ) : ℂ) • (1 : 𝔄) := by
    rw [smul_add, smul_smul, add_assoc, ← add_smul]
    push_cast
    simp
  have e2 : NormedSpace.exp (((t * δ : ℝ) : ℂ) • (1 : 𝔄)) = ((Real.exp (t * δ) : ℝ) : ℂ) • (1 : 𝔄) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [e1, NormedSpace.exp_add_of_commute hc, e2, mul_smul_comm, mul_one, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h

/-- Review: the clause without shift, from the outputs of `exists_latticeVectorTower`. -/
theorem review_unshifted (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (hn : 2 ≤ T.n 0) (hX : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤)
    (W : LatticeSchedule Y T.n T.d T.c)
    (S : StageTower (fun k ↦ NeutralRing C Y (T.n k * (W.R k * W.m k))) H)
    (h : ∀ k, StageAlgebra C Y (T.n k * (W.R k * W.m k)))
    (hΛ : ∀ k, S.Λ k = siteCode (W.copies k) ∘L T.T k)
    (hh : ∀ k, IsSiteHamiltonian Y Y' (two_pos.trans_le (W.two_le_R k)) (W.two_le k)
        (Nat.mul_assoc _ _ _) (W.copies k) (T.K k) (h k)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ extendedTraceNorm (NormedSpace.exp ((-t : ℂ) • stageProjection Y _ (h k)) -
      S.Λ k ∘L (X ^ t) ∘L adjoint (S.Λ k))) atTop (𝓝 0) := by
  have h0 := tendsto_siteHeat Y Y' T hX hn (fun k ↦ two_pos.trans_le (W.two_le_R k)) W.two_le_R
    (fun k ↦ W.two_le k) W.card_le W.energy_lt W.L W.m_le W.isUnitCopies h hh (δ := fun _ ↦ 0)
    tendsto_const_nhds ht
  refine h0.congr fun k ↦ ?_
  rw [hΛ k, Complex.ofReal_zero, zero_smul, add_zero]

/-- Review: the period of one group, L41 §§1, 2, at every puncture. The design does not state it. -/
theorem review_period {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d M : ℕ} [NeZero n]
    {hR : 0 < R} {h : 2 ≤ n * R} {e : n * R * m = M} {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)}
    {K : SpinWords n d →L[ℂ] SpinWords n d} {S : StageAlgebra C Y M}
    (hS : IsSiteHamiltonian Y Y' hR h e b K S) {Sh : SpinWords n d →L[ℂ] SpinWords n d}
    (hSh : IsBinShift (spinWordBasis n d) Sh) (hK : Sh ∘L K = K ∘L Sh) (p : Puncture C) :
    Commute (ringOp p.dual (ringRotation p.obj.obj Y Y' M).toLinearMap ^ (R * m))
      (block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p) := by
  let _ := tensorPowExactPairing Y Y' m
  have _ : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  let W := siteRegroup p.obj.obj p.dual Y m (n * R) e
  let Us := ringOp p.dual (ringRotation p.obj.obj Y Y' M).toLinearMap
  let Ub := ringOp p.dual (ringRotation p.obj.obj (tensorPow Y m) (dualPow Y' m) (n * R)).toLinearMap
  let B := block ((stageEquiv Y M S : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p
  let Hc := clockHamiltonian p.obj.obj p.dual (tensorPow Y m) (dualPow Y' m) b h (programOnData hR K)
  have hW := (siteRegroup_unitary p.obj.obj p.dual Y m (n * R) e).2
  have h1 : (Us ^ m) ∘L W = W ∘L Ub := siteRotation_comp_siteRegroup _ p.obj.property p.dual Y Y' m (n * R) e
  have h2 : (Us ^ (R * m)) ∘L W = W ∘L (Ub ^ R) := by
    refine (congrArg (fun j ↦ (Us ^ j) ∘L W) (Nat.mul_comm R m)).trans ?_
    rw [pow_mul]
    exact pow_comp_of_comp_eq h1 R
  have h3 : B ∘L W = W ∘L Hc := hS p
  have h4 : (Ub ^ R) ∘L Hc = Hc ∘L (Ub ^ R) := commute_ringRotation_pow_clockHamiltonian p.obj.obj p.obj.property
    p.dual (tensorPow Y m) (dualPow Y' m) b h (wordShift_pow_programOnData hR hSh hK.symm).2
  have h5 : ((Us ^ (R * m)) ∘L B) ∘L W = (B ∘L (Us ^ (R * m))) ∘L W := by
    calc _ = (Us ^ (R * m)) ∘L (B ∘L W) := rfl
      _ = ((Us ^ (R * m)) ∘L W) ∘L Hc := by rw [h3]; rfl
      _ = W ∘L ((Ub ^ R) ∘L Hc) := by rw [h2]; rfl
      _ = (W ∘L Hc) ∘L (Ub ^ R) := by rw [h4]; rfl
      _ = B ∘L (W ∘L (Ub ^ R)) := by rw [← h3]; rfl
      _ = _ := by rw [← h2]; rfl
  have h6 := congrArg (· ∘L adjoint W) h5
  simp only [ContinuousLinearMap.comp_assoc] at h6
  change (Us ^ (R * m)) ∘L B = B ∘L (Us ^ (R * m))
  have hW' : W ∘L adjoint W = 1 := hW
  rw [hW'] at h6
  exact h6

theorem review_map_exp {𝔄 E : Type*} [CStarAlgebra 𝔄] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (φ : 𝔄 →⋆ₐ[ℂ] (E →L[ℂ] E)) (a : 𝔄) (z : ℂ) :
    φ (NormedSpace.exp (z • a)) = NormedSpace.exp (z • φ a) := by
  let _ : NormedAlgebra ℚ 𝔄 := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 fun x ↦
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm
  rw [NormedSpace.map_exp φ hc, map_smul]

theorem review_stage {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, CompleteSpace (K k)] {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (S : StageTower K H) (O : S.Observables) (j : ∀ k, K k →ₗᵢ[ℂ] G) (hj : ∀ k ψ, j (k + 1) (S.V k ψ) = j k ψ)
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)) (hσ : ∀ k a ψ, σ k a (j k ψ) = j k (O.π k a ψ))
    (h : ∀ k, O.𝔄 k) (z : ℂ) (m k : ℕ) (hmk : m ≤ k) (ψ : K m) :
    σ k (NormedSpace.exp (z • h k)) (j m ψ) =
      j k (NormedSpace.exp (z • O.π k (h k)) (adjoint (j k).toContinuousLinearMap (j m ψ))) := by
  have hjk : j m ψ = j k (S.stageIsometry hmk ψ) := by
    induction k, hmk using Nat.le_induction with
    | base => rw [S.stageIsometry_refl]; rfl
    | succ k hmk ih => rw [S.stageIsometry_succ hmk, ih]; exact (hj k _).symm
  have hjj (φ : K k) : adjoint (j k).toContinuousLinearMap (j k φ) = φ :=
    ext_inner_left ℂ fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right]; exact (j k).inner_map_map _ _
  rw [hjk, hσ, hjj, review_map_exp]

set_option maxHeartbeats 1000000 in
/-- Review: the consumers. From the outputs of `exists_latticeVectorTower` and the verified limit modules
follow the vacuum statements of L94 and the bare rotations, for the Hamiltonians **without** shift. -/
theorem review_consumer (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (hdyn : NetDynamics A.vacuum Rot X)
    (hRot : A.IsRotationCovariant Rot) (hHaag : A.IsHaagDual) (hinner : A.IsInnerContinuous)
    (T : FiniteSpinTower A Rot X) (hn : 2 ≤ T.n 0) (W : LatticeSchedule D.obj.1 T.n T.d T.c) :
    ∃ (S : StageTower (fun k ↦ NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k))) H)
      (α : ∀ k, StageAlgebra C D.obj.1 (T.n k * (W.R k * W.m k)) →⋆ₐ[ℂ]
        StageAlgebra C D.obj.1 (T.n (k + 1) * (W.R (k + 1) * W.m (k + 1))))
      (hα : ∀ k, Function.Injective (α k))
      (hV : ∀ k a, stageProjection D.obj.1 _ (α k a) ∘L (S.V k).toContinuousLinearMap =
        (S.V k).toContinuousLinearMap ∘L stageProjection D.obj.1 _ a)
      (L : (stageObservables S α hα hV).Local)
      (h : ∀ k, StageAlgebra C D.obj.1 (T.n k * (W.R k * W.m k)))
      (G : Type v) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (j : ∀ k, NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k)) →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
      (σ : ∀ k, StageAlgebra C D.obj.1 (T.n k * (W.R k * W.m k)) →⋆ₐ[ℂ] (G →L[ℂ] G)),
      (∀ ξ, Tendsto (fun k ↦ j k (S.Λ k ξ)) atTop (𝓝 (J ξ))) ∧
      (∀ k a ψ, σ k a (j k ψ) = j k (stageProjection D.obj.1 _ a ψ)) ∧
      -- (3) of L42, in trace norm
      (∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm ((j k).toContinuousLinearMap ∘L
        NormedSpace.exp ((-t : ℂ) • stageProjection D.obj.1 _ (h k)) ∘L adjoint (j k).toContinuousLinearMap -
          J.toContinuousLinearMap ∘L (X ^ t) ∘L adjoint J.toContinuousLinearMap)) atTop (𝓝 0)) ∧
      -- (4) of L42, strongly
      (∀ t : ℝ, 0 < t → ∀ ζ, Tendsto (fun k ↦ σ k (NormedSpace.exp ((-t : ℂ) • h k)) ζ) atTop
        (𝓝 (J ((X ^ t) (adjoint J.toContinuousLinearMap ζ))))) ∧
      -- (5) of L42
      (∀ I, (fun Z ↦ adjoint J.toContinuousLinearMap ∘L Z ∘L J.toContinuousLinearMap) ''
        (L.eventualSupport σ I : Set (G →L[ℂ] G)) = A.algebras I) ∧
      -- bare rotations
      ∃ U : ∀ k, unitary (NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k)) →L[ℂ] NeutralRing C D.obj.1 _),
        (∀ k, (U k : NeutralRing C D.obj.1 _ →L[ℂ] NeutralRing C D.obj.1 _) = ringOp Puncture.unit.dual
          (ringRotation Puncture.unit.obj.obj D.obj.1 D'.obj.1 (T.n k * (W.R k * W.m k))).toLinearMap ^
            (W.R k * W.m k)) ∧
        ∀ (q : ℕ → ℤ) (u : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / T.n k)) atTop (𝓝 u) → ∀ ξ,
          Tendsto (fun k ↦ j k (((U k ^ q k : unitary (NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k)) →L[ℂ]
            NeutralRing C D.obj.1 (T.n k * (W.R k * W.m k)))) : NeutralRing C D.obj.1 _ →L[ℂ] NeutralRing C D.obj.1 _)
            (adjoint (j k).toContinuousLinearMap (J ξ)))) atTop (𝓝 (J ((Rot u : H →L[ℂ] H) ξ))) := by
  have hX := hdyn.extendedTraceNorm_rpow_ne_top
  obtain ⟨S, α, hα, hV, L, h, δ, hΛ, hsurj, hL, hrep, hs, hh, hδ0, hδ, hδ1, hfacts, hheat, hev⟩ :=
    exists_latticeVectorTower D D' hD i hi T hn hX W
  obtain ⟨G, _, _, _, j, hj, hdense⟩ := exists_hilbertDirectLimit S.V
  obtain ⟨J, hJ, -⟩ := S.exists_isometry_tendsto j hj
  let O := stageObservables S α hα hV
  obtain ⟨σ, hσ, hσα⟩ := O.exists_limitRep j hj hdense
  have h3 (t : ℝ) (ht : 0 < t) := tendsto_extendedTraceNorm_heat_of_comparison j J S.Λ S.norm_le_one hJ
    (fun k ↦ NormedSpace.exp ((-t : ℂ) • stageProjection D.obj.1 _ (h k))) (X ^ t) CFC.rpow_nonneg
    (by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ CFC.rpow_nonneg).1 ?_
      rw [CFC.norm_rpow X ht hdyn.nonneg]
      exact Real.rpow_le_one (norm_nonneg _)
        ((CStarAlgebra.norm_le_one_iff_of_nonneg X hdyn.nonneg).2 hdyn.le_one) ht.le) (hX t ht)
    (review_unshifted D.obj.1 D'.obj.1 T hn hX W S h hΛ hh ht)
  refine ⟨S, α, hα, hV, L, h, G, _, _, _, j, J, σ, hJ, hσ, h3, fun t ht ↦ ?_, fun I ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hδ.bddAbove_range
    refine tendsto_represented_heat j J _ (X ^ t) (h3 t ht) hdense
      (fun k ↦ σ k (NormedSpace.exp ((-t : ℂ) • h k))) (Real.exp (t * c)) (fun k ↦ ?_) fun m k hmk ψ ↦ ?_
    · refine (NonUnitalStarAlgHom.norm_apply_le (σ k) _).trans ((review_norm_exp_le (h k) (hδ1 k t ht.le)).trans ?_)
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hc ⟨k, rfl⟩) ht.le)
    · exact review_stage S O j hj σ hσ h _ m k hmk ψ
  · exact L.compress_eventualSupport A hHaag hinner hrep j J hJ σ hσ
      (fun k l hkl x ↦ O.apply_carry σ hσα hkl x) I
  · have hU (k) := siteRotation_comp_siteCode D.obj.1 D'.obj.1 T (two_pos.trans_le (W.two_le_R k)) (W.isUnitCopies k)
    refine ⟨fun k ↦ ⟨_, (hU k).1⟩, fun k ↦ rfl, fun q u hq ξ ↦ ?_⟩
    exact tendsto_emb_zpow_comp_adjoint j J S.Λ S.norm_le_one hJ (fun t ↦ (Rot t : H →L[ℂ] H))
      (by rw [hRot.map_zero]; rfl) (fun s t ↦ by rw [hRot.map_add]; rfl) hRot.continuous _ _
      (fun k ↦ by rw [hΛ]; exact (hU k).2) q u hq ξ

/-- Review: for **every** net with a finite spin tower, also in infinite dimension, all other hypotheses of
`exists_latticeVectorTower` can be met, in every unitary fusion category. -/
theorem review_hypotheses (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (hdyn : NetDynamics A.vacuum Rot X)
    (T₀ : FiniteSpinTower A Rot X) :
    ∃ (D D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing D.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P) (_ : letI := P; IsCentralPairing D D')
      (i : 𝟙_ (Center C) ⟶ D.obj) (_ : IsCentralVacancy i) (T : FiniteSpinTower A Rot X),
      2 ≤ T.n 0 ∧ (∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) ∧ (∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤) ∧
      Nonempty (LatticeSchedule D.obj.1 T.n T.d T.c) := by
  obtain ⟨u, -⟩ := UnitSite.exists_power_eq_one (C := C)
  obtain ⟨E', P, hP⟩ := hasStandardDuals (C := C) u.obj.1
  let _ := P
  let _ := hP
  obtain ⟨e', he', -, Q, hQ1, hQ2⟩ := HalfBraiding.exists_dual (E := u.obj.1) (E' := E') u.obj.2 u.isUnitary
  obtain ⟨T, hn, hc⟩ := T₀.exists_ready
  have hn' (k : ℕ) : 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  exact ⟨u.unitaryObj, ⟨⟨E', e'⟩, he'⟩, P, hP, ⟨⟨Q.coevaluation.hom, hQ1⟩, ⟨Q.evaluation.hom, hQ2⟩⟩,
    u.vacancy, u.isCentralVacancy, T, hn, hc, hdyn.extendedTraceNorm_rpow_ne_top,
    u.nonempty_latticeSchedule T.n T.d hn' T.c⟩

end
end CategoryTheory.Center

#print axioms CategoryTheory.Center.review_hypotheses
#print axioms CategoryTheory.Center.review_latticeArc_cellArc
#print axioms CategoryTheory.Center.review_latticeArc_short
#print axioms CategoryTheory.Center.review_unshifted
#print axioms CategoryTheory.Center.review_period
#print axioms CategoryTheory.Center.review_consumer

section Deps
open Lean Elab Command
partial def review_deps (env : Environment) (seen : NameSet) (acc : NameSet) : List Name → NameSet × NameSet
  | [] => (seen, acc)
  | c :: cs =>
    if seen.contains c then review_deps env seen acc cs else
    let seen := seen.insert c
    match env.getModuleIdxFor? c with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      if (`CftAnyons).isPrefixOf m then review_deps env seen (acc.insert (m ++ c)) cs else review_deps env seen acc cs
    | none => match env.find? c with
      | some ci => review_deps env seen acc ((ci.type.getUsedConstants.toList ++
          ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []) ++ cs)
      | none => review_deps env seen acc cs
elab "#review_deps " n:ident : command => do
  let env ← getEnv
  let (_, acc) := review_deps env {} {} [n.getId]
  let l := acc.toList.map toString |>.filter fun s ↦ (s.splitOn "CftAnyons.Results").length > 1
  logInfo m!"DEPS {n.getId}: {l}"
end Deps
#review_deps CftAnyons.FiniteSpinTower.exists_ready
#review_deps CategoryTheory.Center.UnitSite.nonempty_latticeSchedule
#review_deps CategoryTheory.Center.latticeArc_commute
#review_deps CategoryTheory.Center.latticeArc_le_stageArc
#review_deps CategoryTheory.Center.exists_latticeCollar
#review_deps CategoryTheory.Center.siteCode_isometry
#review_deps CategoryTheory.Center.siteRegroup_comp_idleComparison
#review_deps CategoryTheory.Center.siteRegroup_unitary
#review_deps CategoryTheory.Center.exists_siteGate
#review_deps CategoryTheory.Center.exists_siteLift
#review_deps CategoryTheory.Center.IsSiteHamiltonian.unique
#review_deps CategoryTheory.Center.exists_isSiteHamiltonian
#review_deps CategoryTheory.Center.exists_norm_exp_siteHamiltonian_le
#review_deps CategoryTheory.Center.exists_latticeStageTower
#review_deps CategoryTheory.Center.represents_latticeArc
#review_deps CategoryTheory.Center.exists_siteShift
#review_deps CategoryTheory.Center.tendsto_siteHeat
#review_deps CategoryTheory.Center.tendsto_siteEvolution
#review_deps CategoryTheory.Center.siteRotation_comp_siteCode
#review_deps CategoryTheory.Center.exists_latticeVectorTower
