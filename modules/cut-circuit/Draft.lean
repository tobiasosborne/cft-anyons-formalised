/- STATUS: draft for the four modules `pair-gate-layers`, `creation-layers`, `cut-circuit` and
`cut-refinement` of `proposal.md`. Not library code. Not reviewed. All statements and gates elaborate.
Module 1 is proved from the outputs of `word-fibres`. Modules 2, 3, 4 are stated, not proved; they pass
the numerical test `test_circuit.py`, which follows the definitions of this file.
Needs the definitions of the cut code from the branch `t3/lean-word-fibres` at d4591dc, and main at d15c808.

`sorry`s that are inputs, outputs of other modules:
  `word-fibres`: windowOp_wordFibre, isBinSupportedOn_windowOp, windowOp_mem_unitary
  `label-creation`: createOp_mem_unitary, isBinSupportedOn_createOp, createOp_partialWord,
    createOp_partialWord_of_not
  `spread-isometry`: hasSum_spreadMatrix, exists_spreadIsometry, childPlace_bijective, childPlace_fst,
    gridPoint_childPlace
  `grid-cut-law`: exists_lift_of_cutLaw_ne_zero, sum_hatAmplitude_gridPoint_sq
`sorry`s that belong here: exists_creationLayers (module 2), exists_binCircuit_of_rule (module 3),
  isCreationRule_nearRule, nearRule_childPlace, exists_cutCircuit_of_fixed (module 4).
Definitions that use an input as a proposition: `pairGate` and `creationGate` (unitarity and support),
`parentPlace` and with it `moveGate` (childPlace_bijective). The statements do not mention them.

Differences from `proposal.md`: module 1 needs no letter `j₀`; module 2 holds for `N ≥ 1`; module 4 does
not need that `r` is a homomorphism. Difference from `modules/cyclic-vector-code-exists/Contract.lean`:
`movingFibre` and `IsCutRefinement` need `𝒟` and `𝒟'` complete, because `wordFibre` does. -/
import CftAnyons.Defs.BinCircuit
import CftAnyons.Defs.CircleCuts
import CftAnyons.Defs.CutLaw
import CftAnyons.Defs.CutMoves
import CftAnyons.Defs.LabelCreation
import CftAnyons.Defs.TensorPlaceAll
import CftAnyons.Defs.TensorSlots
import CftAnyons.Defs.TransitionGate
import CftAnyons.Defs.WindowOperator
import CftAnyons.Results.Nets.TensorSlotExtension

namespace CftAnyons
noncomputable section
open Set Function ContinuousLinearMap HilbertTensorPow
open scoped HilbertTensor InnerProductSpace

/-! ## 0. Inputs. LOCAL COPIES, with the types of `db/definitions` and of the interfaces -/

section inputs

/-! ### `word-fibres`, proved in `modules/word-fibres/Draft.lean` for the same definitions -/

section wordFibres
variable {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ}
  (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
  [NeZero n] {A : Set (ZMod n)} (j₀ : J)
  {T : Mask A N g → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)} {z : ℂ}

/-- INPUT `word-fibres.action`. -/
theorem windowOp_wordFibre (x : Fin N → ZMod n × Fin g)
    (hT : IsSlotLocal (placeMask A x) (T (placeMask A x))) (ξ : HilbertTensorPow H N) :
    windowOp b B j₀ T z (wordFibre b B x ξ) = wordFibre b B x (T (placeMask A x) ξ) := sorry

/-- INPUT `word-fibres.support`. -/
theorem isBinSupportedOn_windowOp : IsBinSupportedOn B A (windowOp b B j₀ T z) := sorry

/-- INPUT `word-fibres.unitary`. -/
theorem windowOp_mem_unitary (hT : ∀ c, T c ∈ unitary _) (hl : ∀ c, IsSlotLocal c (T c))
    (hz : ‖z‖ = 1) : windowOp b B j₀ T z ∈ unitary (𝒟 →L[ℂ] 𝒟) := sorry

end wordFibres

/-! ### `label-creation`, proved in `modules/word-fibres/Draft.lean` for the same definitions -/

section labelCreation
variable {𝒟 ι J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {n g : ℕ}
  (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟) {A : Set (ZMod n)} [Fintype A] (t : ι) (j₀ : J)

/-- INPUT `label-creation.unitary`. -/
theorem createOp_mem_unitary (a : (A → CutLetter ι g J) → A × Fin g → ℂ) :
    createOp B t j₀ a ∈ unitary (𝒟 →L[ℂ] 𝒟) := sorry

/-- INPUT `label-creation.support`. -/
theorem isBinSupportedOn_createOp (a : (A → CutLetter ι g J) → A × Fin g → ℂ) :
    IsBinSupportedOn B A (createOp B t j₀ a) := sorry

open Classical in
/-- INPUT `label-creation.action`. -/
theorem createOp_partialWord {s s' : ι} {cond : A × Fin g → A × Fin g → Prop}
    {a : A × Fin g → A × Fin g → A × Fin g → ℂ} {x : ι → Option (ZMod n × Fin g)} (e : ι → J)
    {p p' : ZMod n × Fin g} (ht : x t = none) (h : x s = some p) (h' : x s' = some p')
    (hp : p.1 ∈ A) (hp' : p'.1 ∈ A) (hc : cond (⟨p.1, hp⟩, p.2) (⟨p'.1, hp'⟩, p'.2))
    (ha : ∑ y, ‖a (⟨p.1, hp⟩, p.2) (⟨p'.1, hp'⟩, p'.2) y‖ ^ 2 = 1) :
    createOp B t j₀ (pairAmplitude s s' cond a) (B (partialWord x e)) =
      ∑ y : A × Fin g, a (⟨p.1, hp⟩, p.2) (⟨p'.1, hp'⟩, p'.2) y •
        B (partialWord (Function.update x t (some (y.1.1, y.2))) (Function.update e t j₀)) := sorry

/-- INPUT `label-creation.no-action`. -/
theorem createOp_partialWord_of_not {s s' : ι} {cond : A × Fin g → A × Fin g → Prop}
    {a : A × Fin g → A × Fin g → A × Fin g → ℂ} {x : ι → Option (ZMod n × Fin g)} (e : ι → J)
    (hs : s ≠ t) (hs' : s' ≠ t)
    (hc : ∀ q q' : A × Fin g, x s = some (q.1.1, q.2) → x s' = some (q'.1.1, q'.2) → ¬ cond q q') :
    createOp B t j₀ (pairAmplitude s s' cond a) (B (partialWord x e)) = B (partialWord x e) := sorry

end labelCreation

/-! ### `spread-isometry` -/

section spread

/-- `db: child-place`. -/
def childPlace {n g g' M : ℕ} (m : ℕ) (hg : 2 * g' = M * g) (p : ZMod n × Fin g) (c : Fin M) :
    ZMod m × Fin g' :=
  (((M * (p.1.val * g + p.2.val) + c.val) / g' : ℕ),
    ⟨(M * (p.1.val * g + p.2.val) + c.val) % g', Nat.mod_lt _ <| by
      have := Nat.mul_pos c.pos p.2.pos; omega⟩)

open scoped Classical in
/-- `db: spread-entry`. -/
def spreadEntry {g g' : ℕ} {J : Type*} (M : ℕ) :
    Option (Fin g × J) → Option (Fin g' × J) × Option (Fin g' × J) → ℂ
  | none, (none, none) => 1
  | some (o, e), (some (o', e'), none) =>
    if o'.val / M = o.val ∧ e' = e then ((√M : ℝ) : ℂ)⁻¹ else 0
  | some (o, e), (none, some (o', e')) =>
    if (g' + o'.val) / M = o.val ∧ e' = e then ((√M : ℝ) : ℂ)⁻¹ else 0
  | _, _ => 0

/-- `db: spread-matrix`. -/
def spreadMatrix {ι ι' J : Type*} [Fintype ι'] {g g' : ℕ} (M : ℕ) (f : ι ↪ ι')
    (a : CutLetter ι g J) (x : CutLetter ι' g' J × CutLetter ι' g' J) : ℂ :=
  ∏ l, spreadEntry M (Function.extend f a (fun _ ↦ none) l) (x.1 l, x.2 l)

variable {ι ι' J : Type*} [Fintype ι'] {n m g g' M : ℕ}

open Classical in
/-- INPUT `spread-isometry.columns`. -/
theorem hasSum_spreadMatrix [NeZero M] (hg : 2 * g' = M * g) (f : ι ↪ ι') (a a' : CutLetter ι g J) :
    HasSum (fun x : CutLetter ι' g' J × CutLetter ι' g' J ↦
      starRingEnd ℂ (spreadMatrix M f a x) * spreadMatrix M f a' x) (if a = a' then 1 else 0) := sorry

/-- INPUT `spread-isometry.matrix` and `.action`, as one existence statement; the library has a
definition `spreadIsometry`. -/
theorem exists_spreadIsometry {𝒟 𝒟' : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
    [NeZero n] [NeZero m] [NeZero M] [Fintype ι] [DecidableEq ι]
    (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod m → CutLetter ι' g' J) ℂ 𝒟') (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (f : ι ↪ ι') : ∃ V : 𝒟 →ₗᵢ[ℂ] 𝒟',
      (∀ w w', ⟪B' w', V (B w)⟫_ℂ = ∏ p, spreadMatrix M f (w p)
        (w' (2 * (p.val : ZMod m)), w' (2 * (p.val : ZMod m) + 1))) ∧
      ∀ (x : ι → ZMod n × Fin g) (e : ι → J) (e' : ι' → J), (∀ i, e' (f i) = e i) →
        V (B (placedWord x e)) = (((√M : ℝ) : ℂ)⁻¹) ^ Fintype.card ι • ∑ c : ι → Fin M,
          B' (partialWord (Function.extend f (fun i ↦ some (childPlace m hg (x i) (c i)))
            fun _ ↦ none) e') := sorry

/-- INPUT `spread-isometry.children`. -/
theorem childPlace_bijective [NeZero n] [NeZero m] (hm : m = 2 * n) (hg : 2 * g' = M * g) [NeZero M] :
    Function.Bijective fun q : (ZMod n × Fin g) × Fin M ↦ childPlace m hg q.1 q.2 := sorry

/-- INPUT `spread-isometry.bins`. -/
theorem childPlace_fst [NeZero n] [NeZero m] (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (p : ZMod n × Fin g) (c : Fin M) : (childPlace m hg p c).1 = 2 * (p.1.val : ZMod m) ∨
      (childPlace m hg p c).1 = 2 * (p.1.val : ZMod m) + 1 := sorry

/-- INPUT `spread-isometry.point`. -/
theorem gridPoint_childPlace [NeZero n] [NeZero m] (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (p : ZMod n × Fin g) (c : Fin M) :
    gridPoint (childPlace m hg p c) = gridPoint p + ((c.val / (m * g') : ℝ) : UnitAddCircle) := sorry

end spread

/-! ### `grid-cut-law` -/

section law

/-- INPUT `grid-cut-law.gaps`. -/
theorem exists_lift_of_cutLaw_ne_zero {m : ℕ} [NeZero m] {ξ : Fin m → ℝ} (h₀ : ξ 0 = 0) {q : ℕ}
    (hq : 0 < q) (hge : ∀ i, 1 / q ≤ nextCut ξ i - ξ i) (hlt : ∀ i, nextCut ξ i - ξ i < 1 / 16)
    (k : ℕ) {x : Fin (cutCount m k) → UnitAddCircle} (hx : cutLaw ξ (cutJitter q) k x ≠ 0) (s : ℝ)
    (hs : (s : UnitAddCircle) = x 0) :
    ∃ y : Fin (cutCount m k) → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧ y 0 = s ∧
      ∀ (i : Fin (cutCount m k)) (j : Fin m), i.val / 2 ^ k = j.val →
        |2 ^ k * (nextCut y i - y i) - (nextCut ξ j - ξ j)| ≤ 3 / (64 * q) := sorry

/-- INPUT `grid-cut-law.one_label`. -/
theorem sum_hatAmplitude_gridPoint_sq {q : ℕ} (hq : 0 < q) {n g : ℕ} [NeZero n] (hg : 0 < g) (j : ℕ)
    (hL : 64 * q * 4 ^ j ∣ n * g) (t : UnitAddCircle) :
    ∑ p : ZMod n × Fin g, hatAmplitude (cutJitter q j) (gridPoint p + t) ^ 2 =
      ((n * g : ℕ) : ℝ) := sorry

end law

end inputs

/-! ## 1. `pair-gate-layers` -/

/-- `db: pair-window`. The bins `j'` in the run of four bins that starts at the first child of the
parent of `j`. -/
def InPairWindow {m : ℕ} [NeZero m] (j j' : ZMod m) : Prop :=
  j' ∈ cyclicArc m 4 ((2 * (j.val / 2) : ℕ) : ZMod m)

/-- The run of four bins from `a`, as a set. -/
abbrev pairRun (m : ℕ) [NeZero m] (a : ZMod m) : Set (ZMod m) := (cyclicArc m 4 a : Set (ZMod m))

/-- The first bins of the runs of the layer `r`, `r = 0, 1`: the bins `4 p + 2 r`. -/
def runStarts (m r : ℕ) : List (ZMod m) := (List.range (m / 4)).map fun p ↦ ((4 * p + 2 * r : ℕ) : ZMod m)

/-- A layer of a circuit: a list of gates on pairwise disjoint runs. -/
def IsGateLayer {β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {m w : ℕ} [NeZero m] {b : HilbertBasis (ZMod m → β) ℂ E} (L : List (BinGate b w)) : Prop :=
  L.Pairwise fun G G' ↦ Disjoint (cyclicArc m G.size G.start) (cyclicArc m G'.size G'.start)

section pairGates
variable {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N m g : ℕ} [NeZero m]

/-- The mask shows the label `l` exactly once, at the place `p`. -/
def ShowsOnceAt {A : Set (ZMod m)} (c : Mask A N g) (l : Fin N) (p : A × Fin g) : Prop :=
  ∀ j, c j l = if j = p.1 then some p.2 else none

open Classical in
/-- The operator of one pair of labels in the run from `a`: the gate `U q q'` in the slots `s, t` if the
mask shows `s` exactly once, at `q` in the first parent of the run (R1), and `t` exactly once, at `q'`;
otherwise the identity. -/
def runPairOp (a : ZMod m) {s t : Fin N} (h : s ≠ t)
    (U : ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H))
    (c : Mask (pairRun m a) N g) : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
  if hc : ∃ q : (pairRun m a × Fin g) × (pairRun m a × Fin g),
      ShowsOnceAt c s q.1 ∧ ShowsOnceAt c t q.2 ∧ q.1.1.1 ∈ cyclicArc m 2 a
  then placePair s t h (U (hc.choose.1.1.1, hc.choose.1.2) (hc.choose.2.1.1, hc.choose.2.2)).val
  else 1

variable {κ : Type*} {s t : κ → Fin N} (hst : ∀ i, s i ≠ t i)
  (U : κ → ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) (l : List κ)

/-- The operators of all pairs of the list in the run from `a`. -/
def runPairsOp (a : ZMod m) (c : Mask (pairRun m a) N g) :
    HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
  (l.map fun i ↦ runPairOp a (hst i) (U i) c).prod

omit [NeZero m] in
theorem ShowsOnceAt.eq {A : Set (ZMod m)} {c : Mask A N g} {l : Fin N} {p q : A × Fin g}
    (hp : ShowsOnceAt c l p) (hq : ShowsOnceAt c l q) : p = q := by
  have h := (hp p.1).symm.trans (hq p.1)
  rw [ite_eq_left rfl] at h
  split_ifs at h with h₁
  exact Prod.ext h₁ (Option.some.inj h)

theorem runPairOp_mem_unitary (a : ZMod m) {s t : Fin N} (h : s ≠ t)
    (U : ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H))
    (c : Mask (pairRun m a) N g) : runPairOp a h U c ∈ unitary _ := by
  rw [runPairOp]
  split_ifs with hc
  · exact Unitary.map_mem _ (U _ _).2
  · exact one_mem _

theorem isSlotLocal_runPairOp (a : ZMod m) {s t : Fin N} (h : s ≠ t)
    (U : ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H))
    (c : Mask (pairRun m a) N g) : IsSlotLocal c (runPairOp a h U c) := fun k hk d ↦ by
  rw [runPairOp]
  split_ifs with hc
  · obtain ⟨q, hq₁, hq₂, -⟩ := hc
    have hne {l : Fin N} {p : pairRun m a × Fin g} (hp : ShowsOnceAt c l p) : k ≠ l := by
      rintro rfl
      have := (hk p.1).symm.trans (hp p.1)
      simp at this
    exact (commute_place_placePair h (hne hq₁) (hne hq₂) d _).symm
  · exact Commute.one_left _

theorem runPairsOp_mem_unitary (a : ZMod m) (c : Mask (pairRun m a) N g) :
    runPairsOp hst U l a c ∈ unitary _ := by
  refine Submonoid.list_prod_mem _ fun T hT ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hT
  exact runPairOp_mem_unitary a _ _ c

theorem isSlotLocal_runPairsOp (a : ZMod m) (c : Mask (pairRun m a) N g) :
    IsSlotLocal c (runPairsOp hst U l a c) := by
  rw [runPairsOp]
  induction l with
  | nil => exact IsSlotLocal.one
  | cons i l ih => exact (isSlotLocal_runPairOp a _ _ c).mul ih

/-- The gate of the run from `a` for a list of pairs of labels. -/
def pairGate (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod m → CutLetter (Fin N) g J) ℂ 𝒟) (j₀ : J)
    (a : ZMod m) : BinGate B 4 where
  start := a
  size := 4
  size_le := le_rfl
  op := windowOp b B j₀ (runPairsOp hst U l a) 1
  op_mem_unitary := windowOp_mem_unitary b B j₀ (runPairsOp_mem_unitary hst U l a)
    (isSlotLocal_runPairsOp hst U l a) norm_one
  isBinSupportedOn := isBinSupportedOn_windowOp b B j₀

/-! ### The runs -/

private theorem val_natCast_of_lt {m c : ℕ} [NeZero m] (h : c < m) : ((c : ℕ) : ZMod m).val = c :=
  ZMod.val_natCast_of_lt h

/-- The runs start at the even bins. -/
theorem mem_runStarts_append (hm : 4 ∣ m) {a : ZMod m} :
    a ∈ runStarts m 1 ++ runStarts m 0 ↔ a.val % 2 = 0 := by
  obtain ⟨d, rfl⟩ := hm
  have hd : 4 * d / 4 = d := by omega
  have ha := a.val_lt
  simp only [runStarts, hd, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> rw [val_natCast_of_lt (by omega)] <;> omega
  · intro h
    rcases (by omega : a.val % 4 = 2 ∨ a.val % 4 = 0) with h | h
    · exact .inl ⟨a.val / 4, by omega, by
        rw [show 4 * (a.val / 4) + 2 * 1 = a.val by omega, ZMod.natCast_zmod_val]⟩
    · exact .inr ⟨a.val / 4, by omega, by
        rw [show 4 * (a.val / 4) + 2 * 0 = a.val by omega, ZMod.natCast_zmod_val]⟩

/-- No run occurs twice. -/
theorem nodup_runStarts_append (hm : 4 ∣ m) : (runStarts m 1 ++ runStarts m 0).Nodup := by
  obtain ⟨d, rfl⟩ := hm
  have hd : 4 * d / 4 = d := by omega
  have key (r r' p p' : ℕ) (hr : r < 2) (hr' : r' < 2) (hp : p < d) (hp' : p' < d)
      (h : ((4 * p + 2 * r : ℕ) : ZMod (4 * d)) = ((4 * p' + 2 * r' : ℕ) : ZMod (4 * d))) :
      r = r' ∧ p = p' := by
    have := congrArg ZMod.val h
    rw [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at this
    omega
  have h1 (r : ℕ) (hr : r < 2) : (runStarts (4 * d) r).Nodup := by
    rw [runStarts, hd]
    exact List.nodup_range.map_on fun p hp p' hp' h ↦
      (key r r p p' hr hr (List.mem_range.1 hp) (List.mem_range.1 hp') h).2
  refine (h1 1 one_lt_two).append (h1 0 two_pos) fun a h₁ h₀ ↦ ?_
  simp only [runStarts, hd, List.mem_map, List.mem_range] at h₁ h₀
  obtain ⟨p, hp, rfl⟩ := h₁
  obtain ⟨p', hp', h⟩ := h₀
  exact absurd (key 0 1 p' p two_pos one_lt_two hp' hp h).1 (by decide)

/-- The first parent of a run contains the bin `j` exactly if the run starts at the first child of the
parent of `j`. -/
theorem mem_cyclicArc_two_iff (hm : 4 ∣ m) {a j : ZMod m} (ha : a.val % 2 = 0) :
    j ∈ cyclicArc m 2 a ↔ a = ((2 * (j.val / 2) : ℕ) : ZMod m) := by
  have hj := j.val_lt
  have ha' := a.val_lt
  have hval (r : ℕ) (hr : r < 2) : (a + (r : ZMod m)).val = a.val + r := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_add]
    exact val_natCast_of_lt (by omega)
  rw [mem_cyclicArc]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [hval r hr, show 2 * ((a.val + r) / 2) = a.val by omega, ZMod.natCast_zmod_val]
  · intro h
    have h' := congrArg ZMod.val h
    rw [val_natCast_of_lt (by omega)] at h'
    refine ⟨j.val % 2, by omega, ZMod.val_injective m ?_⟩
    rw [hval _ (by omega)]
    omega

/-- The runs of one layer are pairwise disjoint. -/
theorem pairwise_disjoint_runStarts (hm : 4 ∣ m) (r : ℕ) :
    (runStarts m r).Pairwise fun a a' ↦ Disjoint (cyclicArc m 4 a) (cyclicArc m 4 a') := by
  rw [runStarts, List.pairwise_map]
  refine List.nodup_range.imp_of_mem fun {p p'} hp hp' hne ↦ ?_
  rw [List.mem_range] at hp hp'
  have key (q : ℕ) (hq : q < m / 4) (j : ZMod m) (h : j ∈ cyclicArc m 4 ((4 * q + 2 * r : ℕ) : ZMod m)) :
      (j - ((2 * r : ℕ) : ZMod m)).val / 4 = q := by
    obtain ⟨u, hu, rfl⟩ := mem_cyclicArc.1 h
    have : ((4 * q + 2 * r : ℕ) : ZMod m) + (u : ZMod m) - ((2 * r : ℕ) : ZMod m) =
        ((4 * q + u : ℕ) : ZMod m) := by push_cast; ring
    rw [this, val_natCast_of_lt (by omega)]
    omega
  exact Finset.disjoint_left.2 fun j h h' ↦ hne ((key p hp j h).symm.trans (key p' hp' j h'))

/-! ### The gates on a fibre -/

omit [NeZero m] in
/-- A configuration shows every label at most once. -/
theorem showsOnceAt_placeMask {A : Set (ZMod m)} {x : Fin N → ZMod m × Fin g} {l : Fin N}
    {p : A × Fin g} : ShowsOnceAt (placeMask A x) l p ↔ x l = (p.1.1, p.2) := by
  refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · have := h p.1
    simp only [placeMask, ite_true] at this
    split_ifs at this with h₁
    exact Prod.ext h₁ (Option.some.inj this)
  · simp only [placeMask, h, eq_comm (a := j), Subtype.ext_iff]

open Classical in
/-- What the run from `a` does with one pair of labels of a configuration. -/
theorem runPairOp_placeMask (a : ZMod m) {s t : Fin N} (h : s ≠ t)
    (U : ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H))
    (x : Fin N → ZMod m × Fin g) : runPairOp a h U (placeMask (pairRun m a) x) =
      if (x s).1 ∈ cyclicArc m 2 a ∧ (x t).1 ∈ cyclicArc m 4 a then
        placePair s t h (U (x s) (x t)).val else 1 := by
  rw [runPairOp]
  by_cases hx : (x s).1 ∈ cyclicArc m 2 a ∧ (x t).1 ∈ cyclicArc m 4 a
  · have hs : (x s).1 ∈ cyclicArc m 4 a := by
      obtain ⟨r, hr, h⟩ := mem_cyclicArc.1 hx.1
      exact mem_cyclicArc.2 ⟨r, by omega, h⟩
    have hc : ∃ q : (pairRun m a × Fin g) × (pairRun m a × Fin g),
        ShowsOnceAt (placeMask (pairRun m a) x) s q.1 ∧ ShowsOnceAt (placeMask (pairRun m a) x) t q.2 ∧
          q.1.1.1 ∈ cyclicArc m 2 a :=
      ⟨((⟨_, hs⟩, (x s).2), (⟨_, hx.2⟩, (x t).2)), showsOnceAt_placeMask.2 rfl,
        showsOnceAt_placeMask.2 rfl, hx.1⟩
    rw [dite_eq_left hc, ite_eq_left hx, ← showsOnceAt_placeMask.1 hc.choose_spec.1,
      ← showsOnceAt_placeMask.1 hc.choose_spec.2.1]
  · rw [dite_eq_right, ite_eq_right hx]
    rintro ⟨q, h₁, h₂, h₃⟩
    rw [showsOnceAt_placeMask] at h₁ h₂
    exact hx ⟨by rw [h₁]; exact h₃, by rw [h₂]; exact q.2.1.2⟩

/-- A run acts on a fibre in the slots. -/
theorem pairGate_op_wordFibre (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod m → CutLetter (Fin N) g J) ℂ 𝒟) (j₀ : J) (a : ZMod m)
    (x : Fin N → ZMod m × Fin g) (ζ : HilbertTensorPow H N) :
    (pairGate hst U l b B j₀ a).op (wordFibre b B x ζ) =
      wordFibre b B x (runPairsOp hst U l a (placeMask (pairRun m a) x) ζ) :=
  windowOp_wordFibre b B j₀ x (isSlotLocal_runPairsOp hst U l a _) ζ

/-- A list of runs acts on a fibre in the slots. -/
theorem prod_pairGate_wordFibre (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod m → CutLetter (Fin N) g J) ℂ 𝒟) (j₀ : J) (as : List (ZMod m))
    (x : Fin N → ZMod m × Fin g) (ζ : HilbertTensorPow H N) :
    ((as.map (pairGate hst U l b B j₀)).map BinGate.op).prod (wordFibre b B x ζ) =
      wordFibre b B x ((as.map fun a ↦ runPairsOp hst U l a (placeMask (pairRun m a) x)).prod ζ) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [ih, pairGate_op_wordFibre]

/-! ### Rearranging the product -/

/-- Two products over the same list are multiplied entry by entry if the later factors of the first
commute with the earlier ones of the second. -/
theorem _root_.List.prod_map_mul_of_pairwise {M ι : Type*} [Monoid M] {f f' : ι → M} :
    ∀ {l : List ι}, l.Pairwise (fun i j ↦ Commute (f j) (f' i)) →
      (l.map f).prod * (l.map f').prod = (l.map fun i ↦ f i * f' i).prod
  | [], _ => by simp
  | i :: l, h => by
    rw [List.pairwise_cons] at h
    have hc : Commute (l.map f).prod (f' i) := Commute.list_prod_left _ _ fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact h.1 j hj
    simp only [List.map_cons, List.prod_cons, ← List.prod_map_mul_of_pairwise h.2]
    rw [mul_assoc, ← mul_assoc _ (f' i), hc.eq]
    simp only [mul_assoc]

/-- A product over two lists may be taken in the other order if factors of different entries of the
second list commute. -/
theorem _root_.List.prod_map_prod_map_comm {M ι κ : Type*} [Monoid M] (f : κ → ι → M) {l : List ι}
    (h : l.Pairwise fun i j ↦ ∀ a a', Commute (f a j) (f a' i)) : ∀ as : List κ,
      (as.map fun a ↦ (l.map (f a)).prod).prod = (l.map fun i ↦ (as.map fun a ↦ f a i).prod).prod
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.prod_cons]
    rw [List.prod_map_prod_map_comm f h as]
    refine List.prod_map_mul_of_pairwise (h.imp fun {i j} hij ↦ ?_)
    refine Commute.list_prod_right _ _ fun y hy ↦ ?_
    obtain ⟨a', -, rfl⟩ := List.mem_map.1 hy
    exact hij a a'

open Classical in
/-- All runs together act on a configuration by every gate exactly once (R1). -/
theorem prod_runPairsOp_placeMask (hm : 4 ∣ m)
    (hl : l.Pairwise fun i j ↦ s i ≠ s j ∧ s i ≠ t j ∧ t i ≠ s j ∧ t i ≠ t j)
    (x : Fin N → ZMod m × Fin g) : ((runStarts m 1 ++ runStarts m 0).map fun a ↦
        runPairsOp hst U l a (placeMask (pairRun m a) x)).prod =
      (l.map fun i ↦ if InPairWindow (x (s i)).1 (x (t i)).1 then
        placePair (s i) (t i) (hst i) (U i (x (s i)) (x (t i))).val else 1).prod := by
  simp only [runPairsOp, runPairOp_placeMask]
  rw [List.prod_map_prod_map_comm (fun (a : ZMod m) i ↦
    if (x (s i)).1 ∈ cyclicArc m 2 a ∧ (x (t i)).1 ∈ cyclicArc m 4 a then
      placePair (s i) (t i) (hst i) (U i (x (s i)) (x (t i))).val else 1)]
  · congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    set a₀ : ZMod m := ((2 * ((x (s i)).1.val / 2) : ℕ) : ZMod m) with ha₀
    have hlt := (x (s i)).1.val_lt
    have hmem : a₀ ∈ runStarts m 1 ++ runStarts m 0 := (mem_runStarts_append hm).2 (by
      rw [ha₀, val_natCast_of_lt (by omega)]; omega)
    have hone := List.prod_map_eq_pow_single (l := runStarts m 1 ++ runStarts m 0) a₀ (fun a ↦
      if (x (s i)).1 ∈ cyclicArc m 2 a ∧ (x (t i)).1 ∈ cyclicArc m 4 a then
        placePair (s i) (t i) (hst i) (U i (x (s i)) (x (t i))).val else 1) fun a ha hmem' ↦
      ite_eq_right fun h ↦
        ha ((mem_cyclicArc_two_iff hm ((mem_runStarts_append hm).1 hmem')).1 h.1)
    refine hone.trans ?_
    rw [List.count_eq_one_of_mem (nodup_runStarts_append hm) hmem, pow_one]
    have h₂ : (x (s i)).1 ∈ cyclicArc m 2 a₀ :=
      (mem_cyclicArc_two_iff hm ((mem_runStarts_append hm).1 hmem)).2 ha₀
    simp only [h₂, true_and]
    by_cases hw : (x (t i)).1 ∈ cyclicArc m 4 a₀
    · rw [ite_eq_left hw, ite_eq_left (show InPairWindow (x (s i)).1 (x (t i)).1 from hw)]
    · rw [ite_eq_right hw, ite_eq_right (show ¬ InPairWindow (x (s i)).1 (x (t i)).1 from hw)]
  · refine hl.imp fun {i j} h a a' ↦ ?_
    split_ifs
    · exact commute_placePair_placePair (hst j) (hst i) h.1.symm h.2.2.1.symm h.2.1.symm h.2.2.2.symm _ _
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _

open Classical in
/-- **Module 1, `pair-gate-layers`.** -/
theorem exists_pairGateLayers (hm : 4 ∣ m) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod m → CutLetter (Fin N) g J) ℂ 𝒟)
    (hl : l.Pairwise fun i j ↦ s i ≠ s j ∧ s i ≠ t j ∧ t i ≠ s j ∧ t i ≠ t j) :
    ∃ ℓ₀ ℓ₁ : List (BinGate B 4), IsGateLayer ℓ₀ ∧ IsGateLayer ℓ₁ ∧
      ∀ (x : Fin N → ZMod m × Fin g) (ζ : HilbertTensorPow H N),
        (ℓ₁.map BinGate.op).prod ((ℓ₀.map BinGate.op).prod (wordFibre b B x ζ)) =
          wordFibre b B x ((l.map fun i ↦ if InPairWindow (x (s i)).1 (x (t i)).1 then
            placePair (s i) (t i) (hst i) (U i (x (s i)) (x (t i))).val else 1).prod ζ) := by
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j₀⟩⟩
  · -- without a basis letter there is nothing to do: no pair of labels, or `H = 0`
    refine ⟨[], [], List.Pairwise.nil, List.Pairwise.nil, fun x ζ ↦ ?_⟩
    cases l with
    | nil => rfl
    | cons i l =>
      have : IsEmpty (Fin N → J) := ⟨fun e ↦ hJ.elim (e (s i))⟩
      have h0 (ζ : HilbertTensorPow H N) : ζ = 0 := (b.tensorPow N).repr.injective (by
        ext e; exact this.elim e)
      rw [h0 ζ]
      simp only [map_zero]
  · have hlayer (r : ℕ) : IsGateLayer ((runStarts m r).map (pairGate hst U l b B j₀)) :=
      List.pairwise_map.2 (pairwise_disjoint_runStarts hm r)
    refine ⟨_, _, hlayer 0, hlayer 1, fun x ζ ↦ ?_⟩
    rw [← prod_runPairsOp_placeMask hst U l hm hl x, ← prod_pairGate_wordFibre hst U l b B j₀,
      List.map_append, List.map_append, List.prod_append]
    rfl

end pairGates

/-! ## 2. `creation-layers` -/

section creation
variable {𝒟 J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  {N m g : ℕ} [NeZero m] [NeZero N]

/-- What the creation layers need of the relation `near` and the amplitudes `α`: near places are in the
pair window, there the amplitudes have total square one over all places, and they live in the pair
window. -/
structure IsCreationRule (near : ZMod m × Fin g → ZMod m × Fin g → Prop)
    (α : ZMod m × Fin g → ZMod m × Fin g → ZMod m × Fin g → ℂ) : Prop where
  window : ∀ {q q'}, near q q' → InPairWindow q.1 q'.1
  sum_sq : ∀ {q q'}, near q q' → ∑ y, ‖α q q' y‖ ^ 2 = 1
  support : ∀ {q q' y}, near q q' → α q q' y ≠ 0 → InPairWindow q.1 y.1

/-- The operator that creates the label `2 i + 1` in the run from `a`. R1 and R2 are in the relation. -/
def runCreateOp (B : HilbertBasis (ZMod m → CutLetter (Fin (2 * N)) g J) ℂ 𝒟) (j₀ : J)
    (near : ZMod m × Fin g → ZMod m × Fin g → Prop)
    (α : ZMod m × Fin g → ZMod m × Fin g → ZMod m × Fin g → ℂ) (a : ZMod m) (i : Fin N) : 𝒟 →L[ℂ] 𝒟 :=
  createOp (A := pairRun m a) B (oddLabel i) j₀ (pairAmplitude (evenLabel i) (evenLabel (i + 1))
    (fun q q' ↦ q.1.1 ∈ cyclicArc m 2 a ∧ near (q.1.1, q.2) (q'.1.1, q'.2))
    fun q q' y ↦ α (q.1.1, q.2) (q'.1.1, q'.2) (y.1.1, y.2))

/-- The creation gate of the run from `a`: all new labels, one after the other. -/
def creationGate (B : HilbertBasis (ZMod m → CutLetter (Fin (2 * N)) g J) ℂ 𝒟) (j₀ : J)
    (near : ZMod m × Fin g → ZMod m × Fin g → Prop)
    (α : ZMod m × Fin g → ZMod m × Fin g → ZMod m × Fin g → ℂ) (a : ZMod m) : BinGate B 4 where
  start := a
  size := 4
  size_le := le_rfl
  op := ((List.finRange N).map (runCreateOp B j₀ near α a)).prod
  op_mem_unitary := Submonoid.list_prod_mem _ fun T hT ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hT
    exact createOp_mem_unitary ..
  isBinSupportedOn := by
    induction List.finRange N with
    | nil => exact IsBinSupportedOn.one
    | cons i l ih => exact (isBinSupportedOn_createOp ..).comp ih

/-- **Module 2, `creation-layers`.** The word on the left has the labels `2 i` at `q i` with the letters
`e i`; the labels `2 i + 1` are absent. `N ≥ 2` is not needed. -/
theorem exists_creationLayers (hm : 4 ∣ m) (B : HilbertBasis (ZMod m → CutLetter (Fin (2 * N)) g J) ℂ 𝒟)
    (j₀ : J) {near : ZMod m × Fin g → ZMod m × Fin g → Prop}
    {α : ZMod m × Fin g → ZMod m × Fin g → ZMod m × Fin g → ℂ} (h : IsCreationRule near α) :
    ∃ ℓ₀ ℓ₁ : List (BinGate B 4), IsGateLayer ℓ₀ ∧ IsGateLayer ℓ₁ ∧
      ∀ q : Fin N → ZMod m × Fin g, (∀ i, near (q i) (q (i + 1))) → ∀ e : Fin N → J,
        (ℓ₁.map BinGate.op).prod ((ℓ₀.map BinGate.op).prod
          (B (partialWord (interleave (fun i ↦ some (q i)) fun _ ↦ none) (interleave e fun _ ↦ j₀)))) =
        ∑ y : Fin N → ZMod m × Fin g, (∏ i, α (q i) (q (i + 1)) (y i)) •
          B (placedWord (interleave q y) (interleave e fun _ ↦ j₀)) := sorry

end creation

/-! ## 3. `cut-circuit` -/

section circuit
variable {H 𝒟 𝒟' J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟'] {N n m g g' M : ℕ}

/-- The product of the gates `G i` in the slots `i - 1, i`: first the even `i`, then the odd ones. -/
def movePass [NeZero N] (G : Fin N → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) :
    HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
  (((List.finRange N).filter (fun i ↦ i.val % 2 = 1) ++
    (List.finRange N).filter (fun i ↦ i.val % 2 = 0)).map fun i ↦
      if h : i - 1 ≠ i then placePair (i - 1) i h (G i).val else 1).prod

/-- The product of the gates `K i` in the slots `2 i, 2 i + 1`. -/
def insertPass (K : Fin N → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) :
    HilbertTensorPow H (2 * N) →L[ℂ] HilbertTensorPow H (2 * N) :=
  ((List.finRange N).map fun i ↦
    placePair (evenLabel i) (oddLabel i) (evenLabel_ne_oddLabel i i) (K i).val).prod

/-- **Module 3, `cut-circuit`.** -/
theorem exists_binCircuit_of_rule [NeZero n] [NeZero m] [NeZero M] [NeZero N] (hN : Even N)
    (hn : Even n) (hm : m = 2 * n) (hg : 2 * g' = M * g) (b : HilbertBasis J ℂ H) (j₀ : J)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod m → CutLetter (Fin (2 * N)) g' J) ℂ 𝒟')
    {near : ZMod m × Fin g' → ZMod m × Fin g' → Prop}
    {α : ZMod m × Fin g' → ZMod m × Fin g' → ZMod m × Fin g' → ℂ} (h : IsCreationRule near α)
    (G K : Fin N → ZMod m × Fin g' → ZMod m × Fin g' → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) :
    ∃ C : BinCircuit n m hm B B' 8 4, ∀ x : Fin N → ZMod n × Fin g,
      (∀ (c : Fin N → Fin M) (i : Fin N),
        near (childPlace m hg (x i) (c i)) (childPlace m hg (x (i + 1)) (c (i + 1)))) →
      ∀ ζ : HilbertTensorPow H N, C.op (wordFibre b B x ζ) =
        ∑ c : Fin N → Fin M, ∑ y : Fin N → ZMod m × Fin g',
          let x' := fun i ↦ childPlace m hg (x i) (c i)
          ((((√M : ℝ) : ℂ)⁻¹) ^ N * ∏ i, α (x' i) (x' (i + 1)) (y i)) •
            wordFibre b B' (interleave x' y) (insertPass (fun i ↦ K i (x' i) (y i))
              (fillSlots evenLabel (b j₀) (b.orthonormal.norm_eq_one j₀)
                (movePass (fun i ↦ G i (x' (i - 1)) (x' i)) ζ))) := sorry

end circuit

/-! ## 4. `cut-refinement` -/

section refinement
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### LOCAL COPIES of the definitions of the tranche law, `modules/cyclic-vector-code-exists/Contract.lean` -/

/-- One step from the places `x` to the places `z`: moves from `W` at `x` to `W'` at the even entries of
`z`, the filling with `ω`, and the insertion from `S` to `W'` at the odd entries of `z`. No net. -/
def cutStep {N : ℕ} [NeZero N] (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)) (ω : H)
    (hω : ‖ω‖ = 1) (x : Fin N → UnitAddCircle) (z : Fin (2 * N) → UnitAddCircle) :
    HilbertTensorPow H N →L[ℂ] HilbertTensorPow H (2 * N) :=
  (insertGates (fun i ↦ S (z (oddLabel i))) fun i ↦ W' (z (oddLabel i))).val ∘L
    (fillSlots evenLabel ω hω).toContinuousLinearMap ∘L
      (moveGates (fun i ↦ W (x i)) fun i ↦ W' (z (evenLabel i))).val

section code
variable {𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  {𝒟' : Type*} [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
  {J : Type*} {N n g n' g' M : ℕ} [NeZero n] [NeZero n']

/-- The encoding at the places `x` in moving coordinates: slot `l` is first turned back by `x l`. -/
def movingFibre (r : UnitAddCircle → unitary (H →L[ℂ] H)) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (x : Fin N → ZMod n × Fin g) :
    HilbertTensorPow H N →L[ℂ] 𝒟 :=
  (wordFibre b B x).toContinuousLinearMap ∘L placeAll fun l ↦ (r (-gridPoint (x l))).val

/-- `V` sends the moving fibre at `x` to a sum over the child places `x'` of `x` and all places `y` of
the new labels, with uniform amplitudes for `x'`, hats of width `ε` around the middles of the cells of
`x'` for `y`, and the step from `x` to the interleaved places in the slots. No net. -/
def IsCutRefinement [NeZero N] (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)) (ω : H) (hω : ‖ω‖ = 1)
    (r : UnitAddCircle → unitary (H →L[ℂ] H)) (ε : ℝ) (b : HilbertBasis J ℂ H)
    (hg : 2 * g' = M * g) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (2 * N)) g' J) ℂ 𝒟')
    (x : Fin N → ZMod n × Fin g) (V : 𝒟 →L[ℂ] 𝒟') : Prop :=
  ∀ ζ, V (movingFibre r b B x ζ) =
    ∑ c : Fin N → Fin M, ∑ y : Fin N → ZMod n' × Fin g',
      let x' := fun i ↦ childPlace n' hg (x i) (c i)
      (((√(M * (n' * g')) ^ N)⁻¹ * ∏ i, hatAmplitude ε (gridPoint (y i) - gridPoint (x' i) -
          ((‖gridPoint (x' (i + 1)) - gridPoint (x' i)‖ / 2 : ℝ) : UnitAddCircle)) : ℝ) : ℂ) •
        movingFibre r b B' (interleave x' y) (cutStep W W' S ω hω (fun i ↦ gridPoint (x i))
          (fun l ↦ gridPoint (interleave x' y l)) ζ)

end code

/-! ### The concrete choice of the rule and of the gates -/

section choice
variable {m g' : ℕ} [NeZero m]

/-- The relation of the design: `q'` lies `t` turns after `q` with `3 / (4 q 2^k) ≤ t ≤ 1 / n`, `m = 2 n`. -/
def nearRule (q k n : ℕ) (p p' : ZMod m × Fin g') : Prop :=
  ∃ t : ℝ, 3 / (4 * q * 2 ^ k) ≤ t ∧ t ≤ 1 / n ∧ gridPoint p' = gridPoint p + (t : UnitAddCircle)

/-- The amplitudes of the design: the hat of width `ε` around the middle, times `(m g')^(-1/2)`. -/
def midAmplitude (ε : ℝ) (p p' y : ZMod m × Fin g') : ℂ :=
  (((√(m * g'))⁻¹ * hatAmplitude ε (gridPoint y - gridPoint p -
    ((‖gridPoint p' - gridPoint p‖ / 2 : ℝ) : UnitAddCircle)) : ℝ) : ℂ)

/-- A two-slot unitary in moving coordinates, from the places `u, v` to the places `u', v'`. -/
def framedGate (r : UnitAddCircle → unitary (H →L[ℂ] H)) (T : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H))
    (u v u' v' : UnitAddCircle) : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
  ⟨HilbertTensor.map (r (-u')).val (r (-v')).val, HilbertTensor.map_mem_unitary (r _).2 (r _).2⟩ * T *
    star ⟨HilbertTensor.map (r (-u)).val (r (-v)).val, HilbertTensor.map_mem_unitary (r _).2 (r _).2⟩

/-- The coarse place under a fine one. -/
def parentPlace {n g M : ℕ} [NeZero n] [NeZero M] (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (p : ZMod m × Fin g') : ZMod n × Fin g :=
  ((Equiv.ofBijective _ (childPlace_bijective hm hg)).symm p).1

/-- The move gate at the cut `i`, the places of the labels `i - 1` and `i` being `p` and `p'`. The even
cuts are moved first: their gate turns from the old frames to the new ones. -/
def moveGate {N n g M : ℕ} [NeZero n] [NeZero M] (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (W W' : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)) (r : UnitAddCircle → unitary (H →L[ℂ] H)) (i : Fin N)
    (p p' : ZMod m × Fin g') : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
  let T := transitionGate (W (gridPoint (parentPlace hm hg p'))) (W' (gridPoint p'))
  if i.val % 2 = 0 then
    framedGate r T (gridPoint (parentPlace hm hg p)) (gridPoint (parentPlace hm hg p')) (gridPoint p)
      (gridPoint p')
  else framedGate r T (gridPoint p) (gridPoint p') (gridPoint p) (gridPoint p')

/-- The insertion gate, the old label at `p` and the new one at `y`. -/
def insertGate (W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)) (r : UnitAddCircle → unitary (H →L[ℂ] H))
    (p y : ZMod m × Fin g') : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
  framedGate r (transitionGate (S (gridPoint y)) (W' (gridPoint y))) (gridPoint p) (gridPoint y)
    (gridPoint p) (gridPoint y)

/-- The rule of the design is a creation rule. `n` need not be a power of two, and nothing about the
reference cuts enters. -/
theorem isCreationRule_nearRule {q k n : ℕ} [NeZero n] (hq : 0 < q) (hn : Even n) (hm : m = 2 * n)
    (hg' : 0 < g') (hL : 64 * q * 4 ^ (k + 1) ∣ m * g') :
    IsCreationRule (nearRule (m := m) (g' := g') q k n) (midAmplitude (cutJitter q (k + 1))) := sorry

/-- Configurations of nonzero amplitude are near, with all their children. -/
theorem nearRule_childPlace {m₀ : ℕ} [NeZero m₀] {ξ : Fin m₀ → ℝ} (h₀ : ξ 0 = 0) {q : ℕ}
    (hq : 0 < q) (hge : ∀ i, 1 / q ≤ nextCut ξ i - ξ i) (hlt : ∀ i, nextCut ξ i - ξ i < 1 / 16)
    (k : ℕ) {n g M : ℕ} [NeZero n] (hnk : n ≤ 8 * 2 ^ k) (hm : m = 2 * n) (hg' : 0 < g')
    (hg : 2 * g' = M * g) (hL : 64 * q * 4 ^ k ∣ n * g) {x : Fin (cutCount m₀ k) → ZMod n × Fin g}
    (hx : cutLaw ξ (cutJitter q) k (fun i ↦ gridPoint (x i)) ≠ 0) (c : Fin (cutCount m₀ k) → Fin M)
    (i : Fin (cutCount m₀ k)) :
    nearRule q k n (childPlace m hg (x i) (c i)) (childPlace m hg (x (i + 1)) (c (i + 1))) := sorry

end choice

/-- Module 4 without the hypothesis that `r` is a homomorphism, which is not needed. -/
theorem exists_cutCircuit_of_fixed {m : ℕ} [NeZero m] (hm : Even m) {ξ : Fin m → ℝ} (h₀ : ξ 0 = 0) {q : ℕ}
    (hq : 0 < q) (hge : ∀ i, 1 / q ≤ nextCut ξ i - ξ i) (hlt : ∀ i, nextCut ξ i - ξ i < 1 / 16)
    (k : ℕ) {n n' g g' M : ℕ} [NeZero n] [NeZero n'] (hn : Even n) (hnk : n ≤ 8 * 2 ^ k)
    (hn' : n' = 2 * n) (hg' : 0 < g') (hg : 2 * g' = M * g) (hL : 64 * q * 4 ^ k ∣ n * g)
    (hL' : 64 * q * 4 ^ (k + 1) ∣ n' * g') (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H))
    {ω : H} (hω : ‖ω‖ = 1) (r : UnitAddCircle → unitary (H →L[ℂ] H)) (hrω : ∀ t, (r t).val ω = ω)
    {J 𝒟 𝒟' : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
    [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
    (b : HilbertBasis J ℂ H) {j₀ : J} (hb : b j₀ = ω)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount m k)) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (cutCount m (k + 1))) g' J) ℂ 𝒟') :
    ∃ C : BinCircuit n n' hn' B B' 8 4, ∀ x : Fin (cutCount m k) → ZMod n × Fin g,
      cutLaw ξ (cutJitter q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
        IsCutRefinement W W' S ω hω r (cutJitter q (k + 1)) b hg B B' x C.op := sorry

/-- **Module 4, `cut-refinement`**, word for word `exists_cutCircuit` of
`modules/cyclic-vector-code-exists/Contract.lean`. -/
theorem exists_cutCircuit {m : ℕ} [NeZero m] (hm : Even m) {ξ : Fin m → ℝ} (h₀ : ξ 0 = 0) {q : ℕ}
    (hq : 0 < q) (hge : ∀ i, 1 / q ≤ nextCut ξ i - ξ i) (hlt : ∀ i, nextCut ξ i - ξ i < 1 / 16)
    (k : ℕ) {n n' g g' M : ℕ} [NeZero n] [NeZero n'] (hn : Even n) (hnk : n ≤ 8 * 2 ^ k)
    (hn' : n' = 2 * n) (hg' : 0 < g') (hg : 2 * g' = M * g) (hL : 64 * q * 4 ^ k ∣ n * g)
    (hL' : 64 * q * 4 ^ (k + 1) ∣ n' * g') (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H))
    {ω : H} (hω : ‖ω‖ = 1) (r : UnitAddCircle → unitary (H →L[ℂ] H))
    (_hr : ∀ s t, r (s + t) = r s * r t) (hrω : ∀ t, (r t).val ω = ω)
    {J 𝒟 𝒟' : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
    [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
    (b : HilbertBasis J ℂ H) {j₀ : J} (hb : b j₀ = ω)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount m k)) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (cutCount m (k + 1))) g' J) ℂ 𝒟') :
    ∃ C : BinCircuit n n' hn' B B' 8 4, ∀ x : Fin (cutCount m k) → ZMod n × Fin g,
      cutLaw ξ (cutJitter q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
        IsCutRefinement W W' S ω hω r (cutJitter q (k + 1)) b hg B B' x C.op :=
  exists_cutCircuit_of_fixed hm h₀ hq hge hlt k hn hnk hn' hg' hg hL hL' W W' S hω r hrω b hb B B'

end refinement

#print axioms exists_pairGateLayers
#print axioms prod_runPairsOp_placeMask
#print axioms pairwise_disjoint_runStarts

end
end CftAnyons
