/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SectorClockChart.Arcs
public import CftAnyons.Results.Carrier.SectorClockChart.Coordinates
public import CftAnyons.Results.Carrier.SectorClockChart.Pieces
public import CftAnyons.Results.Carrier.SectorClockChart.ProgramEdges

/-!
# The branch words read from the mark

Module `sector-clock-chart`. The words of the collecting branch, with the coordinates of their
sectors, the two collecting moves and the program on the final head.

The branch word `k` with the data `b` has the mark `P` in the cell `0`, the letters `D` in the cells
`1, …, k`, the head in the cell `k + 1`, which stores the first `k + 2` data of `b`, and the letter
`R` with its datum in every later cell. The head exists only if these data are a prefix of a sparse
word, that is, if the basis vector of `b` lies in `sparsePrefixSpace n R V (k + 2)`.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct InnerProductSpace

section Letters

variable {Q : Type*} {n R : ℕ} {V : Type*}

/-- The word of data agrees with a sparse word on the first `l` cells. -/
private def IsPrefix (l : ℕ) (b : Fin (n * R) → Option V) : Prop :=
  ∃ (s : Fin R) (x : Fin n → V), ∀ t : Fin (n * R), (t : ℕ) < l → b t = sparseWord s x t

/-- A sparse prefix has sparse prefixes. -/
private theorem isPrefix_mono {l l' : ℕ} {b : Fin (n * R) → Option V} (h : l ≤ l')
    (hb : IsPrefix l' b) : IsPrefix l b := by
  obtain ⟨s, x, hs⟩ := hb
  exact ⟨s, x, fun t ht ↦ hs t (ht.trans_le h)⟩

/-- The basis vector of a word lies in a sparse prefix space only if the word has a sparse
prefix. -/
private theorem single_mem_sparsePrefixSpace_iff [Fintype V] [DecidableEq V] {l : ℕ}
    {b : Fin (n * R) → Option V} :
    EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V l ↔ IsPrefix l b := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.subset_span ⟨b, rfl, h⟩⟩
  by_contra hb
  have key : sparsePrefixSpace n R V l ≤
      LinearMap.ker (EuclideanSpace.proj (𝕜 := ℂ) b).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl, hw⟩
    have hbw : b ≠ w := fun e ↦ hb (e ▸ hw)
    simp [hbw]
  simpa using key h

/-- The payload of the collecting head in the cell `i`: the data of the cells up to its own. -/
private def headPayload (i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 ≤ n * R) (b : Fin (n * R) → Option V)
    (hb : IsPrefix (i + 1) b) : Payload n R V (.G () i hi hi') :=
  ⟨fun t ↦ b (Fin.castLE hi' t), by
    obtain ⟨s, x, h⟩ := hb
    exact ⟨s, x, fun t ↦ h _ t.isLt⟩⟩

/-- The letter in the cell `i` after the mark of the branch word `k` with the data `b`. -/
private def branchLetter (q : Q) (k : Fin (n * R - 1)) (b : Fin (n * R) → Option V)
    (hb : IsPrefix (k + 2) b) (i : Fin (n * R)) : SectorLetter Q n R V :=
  if h₀ : i.val = 0 then ⟨.P q, ⟨Fin.elim0, trivial⟩⟩
  else if h₁ : i.val < k.val + 1 then
    ⟨.D q i (by omega) (by omega), ⟨Fin.elim0, trivial⟩⟩
  else if i.val = k.val + 1 then
    ⟨.G q (k + 1) (by omega) (by omega), headPayload (k + 1) (by omega) (by omega) b hb⟩
  else ⟨.R, ⟨fun _ ↦ b i, trivial⟩⟩

section Values

variable (q : Q) {k : Fin (n * R - 1)} {b : Fin (n * R) → Option V} {i : Fin (n * R)}

private theorem branchLetter_zero (hb : IsPrefix (k + 2) b) (hi : i.val = 0) :
    branchLetter q k b hb i = ⟨.P q, ⟨Fin.elim0, trivial⟩⟩ := dite_eq_left hi

private theorem branchLetter_of_lt (hb : IsPrefix (k + 2) b) (hi : 1 ≤ i.val)
    (hi' : i.val < k.val + 1) :
    branchLetter q k b hb i = ⟨.D q i hi (by omega), ⟨Fin.elim0, trivial⟩⟩ :=
  (dite_eq_right (by omega)).trans (dite_eq_left hi')

private theorem branchLetter_head (hb : IsPrefix (k + 2) b) (hi : i.val = k.val + 1) :
    branchLetter q k b hb i = ⟨.G q (k + 1) (by omega) (by omega),
      headPayload (k + 1) (by omega) (by omega) b hb⟩ :=
  (dite_eq_right (by omega)).trans ((dite_eq_right (by omega)).trans (ite_eq_left hi))

private theorem branchLetter_of_gt (hb : IsPrefix (k + 2) b) (hi : k.val + 1 < i.val) :
    branchLetter q k b hb i = ⟨.R, ⟨fun _ ↦ b i, trivial⟩⟩ :=
  (dite_eq_right (by omega)).trans ((dite_eq_right (by omega)).trans (ite_eq_right (by omega)))

end Values

/-- A decorated letter is its clock letter with a payload. -/
private theorem exists_payload {a : ClockLetter Q (n * R)} {l : SectorLetter Q n R V}
    (h : l.1 = a) : ∃ x, l = ⟨a, x⟩ := by
  cases h
  exact ⟨_, rfl⟩

/-- The data of a branch word are determined by its letters. -/
private theorem branchLetter_injective (q : Q) (k : Fin (n * R - 1)) :
    Function.Injective fun b : {b : Fin (n * R) → Option V // IsPrefix (k + 2) b} ↦
      branchLetter q k b.1 b.2 := by
  intro b b' h
  refine Subtype.ext (funext fun t ↦ ?_)
  by_cases ht : t.val < k.val + 2
  · have e := congrFun h ⟨k + 1, by omega⟩
    have e' := (branchLetter_head q b.2 rfl).symm.trans (e.trans (branchLetter_head q b'.2 rfl))
    exact congrFun (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e').2))
      (⟨t, ht⟩ : Fin (k + 1 + 1))
  · have e' := (branchLetter_of_gt q b.2 (by omega)).symm.trans
      ((congrFun h t).trans (branchLetter_of_gt q b'.2 (by omega)))
    exact congrFun (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e').2)) (0 : Fin 1)

/-- The families of decorated letters over a branch word are the words with a sparse prefix. -/
private theorem forall_eq_branchLetter_iff [NeZero (n * R)] (q : Q) (k : Fin (n * R - 1))
    (μ : Fin (n * R) → SectorLetter Q n R V) :
    (∀ r, (μ r).1 = clockPathWord q 0 (.branch k) r) ↔
      ∃ b : {b : Fin (n * R) → Option V // IsPrefix (k + 2) b}, μ = branchLetter q k b.1 b.2 := by
  have h₀ {r : Fin (n * R)} (hr : r.val = 0) : clockPathWord q 0 (.branch k) r = .P q := by
    simp only [clockPathWord, sub_zero]
    exact dite_eq_left hr
  have h₁ {r : Fin (n * R)} (hr : 1 ≤ r.val) (hr' : r.val < k.val + 1) :
      clockPathWord q 0 (.branch k) r = .D q r hr (by omega) := by
    simp only [clockPathWord, sub_zero]
    exact (dite_eq_right (by omega)).trans (dite_eq_left hr')
  have h₂ {r : Fin (n * R)} (hr : r.val = k.val + 1) :
      clockPathWord q 0 (.branch k) r = .G q (k + 1) (by omega) (by omega) := by
    simp only [clockPathWord, sub_zero]
    exact (dite_eq_right (by omega)).trans ((dite_eq_right (by omega)).trans (ite_eq_left hr))
  have h₃ {r : Fin (n * R)} (hr : k.val + 1 < r.val) :
      clockPathWord q 0 (.branch k) r = .R := by
    simp only [clockPathWord, sub_zero]
    exact (dite_eq_right (by omega)).trans
      ((dite_eq_right (by omega)).trans (ite_eq_right (by omega)))
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_payload ((h ⟨k + 1, by omega⟩).trans (h₂ rfl))
    have hR (r : Fin (n * R)) (hr : k.val + 1 < r.val) :
        ∃ d, μ r = ⟨.R, ⟨fun _ ↦ d, trivial⟩⟩ := by
      obtain ⟨p, hp⟩ := exists_payload ((h r).trans (h₃ hr))
      exact ⟨p.1 (0 : Fin 1), hp.trans (congrArg (Sigma.mk _) (Subtype.ext (funext fun t ↦
        congrArg p.1 (Subsingleton.elim (α := Fin 1) t 0))))⟩
    choose d hd using hR
    let b (t : Fin (n * R)) : Option V :=
      if ht : t.val < k.val + 2 then x.1 (⟨t, ht⟩ : Fin (k + 1 + 1)) else d t (by omega)
    have hbx {t : Fin (n * R)} (ht : t.val < k.val + 2) :
        b t = x.1 (⟨t, ht⟩ : Fin (k + 1 + 1)) := dite_eq_left ht
    have hbd {t : Fin (n * R)} (ht : k.val + 1 < t.val) : b t = d t ht :=
      dite_eq_right (by omega)
    have hb : IsPrefix (k + 2) b := by
      obtain ⟨s, u, hs⟩ := x.2
      exact ⟨s, u, fun t ht ↦ (hbx ht).trans (hs (⟨t, ht⟩ : Fin (k + 1 + 1)))⟩
    refine ⟨⟨b, hb⟩, funext fun r ↦ ?_⟩
    obtain hr | hr := Nat.eq_zero_or_pos r.val
    · obtain ⟨p, hp⟩ := exists_payload ((h r).trans (h₀ hr))
      refine hp.trans (.trans ?_ (branchLetter_zero q hb hr).symm)
      exact congrArg (Sigma.mk _) (Subtype.ext (funext fun t ↦
        (show Fin 0 from t).elim0))
    obtain hr' | hr' | hr' := lt_trichotomy r.val (k.val + 1)
    · obtain ⟨p, hp⟩ := exists_payload ((h r).trans (h₁ hr hr'))
      refine hp.trans (.trans ?_ (branchLetter_of_lt q hb hr hr').symm)
      exact congrArg (Sigma.mk _) (Subtype.ext (funext fun t ↦
        (show Fin 0 from t).elim0))
    · have e : r = ⟨k + 1, by omega⟩ := Fin.ext hr'
      refine (congrArg μ e).trans (hx.trans (.trans ?_ (branchLetter_head q hb hr').symm))
      exact congrArg (Sigma.mk _) (Subtype.ext (funext fun t ↦
        (hbx (t := Fin.castLE (by omega) (show Fin (k + 1 + 1) from t)) t.isLt).symm))
    · refine (hd r hr').trans (.trans ?_ (branchLetter_of_gt q hb hr').symm)
      exact congrArg (Sigma.mk _) (Subtype.ext (funext fun _ ↦ (hbd hr').symm))
  · rintro ⟨b, rfl⟩ r
    obtain hr | hr := Nat.eq_zero_or_pos r.val
    · rw [h₀ hr, branchLetter_zero q b.2 hr]
    obtain hr' | hr' | hr' := lt_trichotomy r.val (k.val + 1)
    · rw [h₁ hr hr', branchLetter_of_lt q b.2 hr hr']
    · rw [h₂ hr', branchLetter_head q b.2 hr']
    · rw [h₃ hr', branchLetter_of_gt q b.2 hr']

/-- The cell `r` after the mark, on the ring. -/
private theorem clockPathWord_rotate {N : ℕ} [NeZero N] (q : Q) (j : Fin N) (s : ClockStep N)
    (r : Fin N) :
    clockPathWord q j s ((finRotate N ^ (j : ℕ)) r) = clockPathWord q 0 s r := by
  have h : (finRotate N ^ (j : ℕ)) r = j + r := by
    apply Fin.ext
    rw [val_finRotate_pow, Fin.val_add, add_comm]
  rw [h, clockPathWord_add]

end Letters

section Words

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} {X : C}
  (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (q : Q) (k : Fin (n * R - 1))
  (b : Fin (n * R) → Option V)

open Classical in
/-- The unit letters of the branch word `k`. The value in the cell of the mark is not used, and
nothing is claimed for the data `b` without a sparse prefix. -/
private def branchUnit (i : Fin (n * R)) : 𝟙_ C ⟶ X :=
  if h₀ : i.val = 0 then v ⟨.R, ⟨fun _ ↦ none, trivial⟩⟩
  else if h₁ : i.val < k.val + 1 then
    v ⟨.D q i (by omega) (by omega), ⟨Fin.elim0, trivial⟩⟩
  else if h₂ : i.val = k.val + 1 ∧ IsPrefix (k + 2) b then
    v ⟨.G q (k + 1) (by omega) (by omega), headPayload (k + 1) (by omega) (by omega) b h₂.2⟩
  else v ⟨.R, ⟨fun _ ↦ b i, trivial⟩⟩

/-- The branch word, read from the mark. -/
private def branchWord [NeZero (n * R)] : T.mark q ⟶ tensorPow X (n * R) :=
  markWord (v ⟨.P q, ⟨Fin.elim0, trivial⟩⟩ : T.mark q ⟶ X) id (n * R) 0 (branchUnit v q k b)

variable {k b}

omit [Preadditive C] [Linear ℂ C] in
private theorem branchUnit_zero {i : Fin (n * R)} (hi : i.val = 0) :
    branchUnit v q k b i = v ⟨.R, ⟨fun _ ↦ none, trivial⟩⟩ := dite_eq_left hi

omit [Preadditive C] [Linear ℂ C] in
private theorem branchUnit_of_lt {i : Fin (n * R)} (hi : 1 ≤ i.val) (hi' : i.val < k.val + 1) :
    branchUnit v q k b i = v ⟨.D q i hi (by omega), ⟨Fin.elim0, trivial⟩⟩ :=
  (dite_eq_right (by omega)).trans (dite_eq_left hi')

omit [Preadditive C] [Linear ℂ C] in
private theorem branchUnit_head (hb : IsPrefix (k + 2) b) {i : Fin (n * R)}
    (hi : i.val = k.val + 1) : branchUnit v q k b i =
      v ⟨.G q (k + 1) (by omega) (by omega), headPayload (k + 1) (by omega) (by omega) b hb⟩ :=
  (dite_eq_right (by omega)).trans ((dite_eq_right (by omega)).trans (dite_eq_left ⟨hi, hb⟩))

omit [Preadditive C] [Linear ℂ C] in
private theorem branchUnit_of_gt {i : Fin (n * R)} (hi : k.val + 1 < i.val) :
    branchUnit v q k b i = v ⟨.R, ⟨fun _ ↦ b i, trivial⟩⟩ :=
  (dite_eq_right (by omega)).trans ((dite_eq_right (by omega)).trans (dite_eq_right (by omega)))

omit [Preadditive C] [Linear ℂ C] in
/-- The unit letters are the letters of the word, together with their objects. -/
private theorem sigma_branchLetter (hb : IsPrefix (k + 2) b) {i : Fin (n * R)} (hi : i.val ≠ 0) :
    (⟨T.obj (branchLetter q k b hb i).1, v (branchLetter q k b hb i)⟩ : Σ D, D ⟶ X) =
      ⟨𝟙_ C, branchUnit v q k b i⟩ := by
  have key {l : SectorLetter Q n R V} (h : branchLetter q k b hb i = l) :
      (⟨_, v (branchLetter q k b hb i)⟩ : Σ D, D ⟶ X) = ⟨_, v l⟩ :=
    congrArg (fun l ↦ (⟨T.obj l.1, v l⟩ : Σ D, D ⟶ X)) h
  have key' {f : 𝟙_ C ⟶ X} (h : branchUnit v q k b i = f) :
      (⟨𝟙_ C, f⟩ : Σ D, D ⟶ X) = ⟨𝟙_ C, branchUnit v q k b i⟩ := by rw [h]
  obtain h | h | h := lt_trichotomy i.val (k.val + 1)
  · have hi' : 1 ≤ i.val := by omega
    exact (key (branchLetter_of_lt q hb hi' h)).trans (key' (branchUnit_of_lt v q hi' h))
  · exact (key (branchLetter_head q hb h)).trans (key' (branchUnit_head v q hb h))
  · exact (key (branchLetter_of_gt q hb h)).trans (key' (branchUnit_of_gt v q h))

variable (k b)

omit [Linear ℂ C] in
/-- The word of the letters is the branch word, up to a unitary. -/
private theorem exists_objectWord_eq_branchWord [DaggerMonoidal C] [NeZero (n * R)]
    (hb : IsPrefix (k + 2) b) :
    ∃ E : wordObj (n * R) (fun i ↦ T.obj (branchLetter q k b hb i).1) ≅ T.mark q,
      E.IsUnitary ∧ objectWord (n * R) (fun i ↦ v (branchLetter q k b hb i)) =
        E.hom ≫ branchWord v q k b :=
  exists_objectWord_eq_markWord_of_sigma _ (v ⟨.P q, ⟨Fin.elim0, trivial⟩⟩ : T.mark q ⟶ X)
    (branchUnit v q k b)
    (congrArg (fun l ↦ (⟨T.obj l.1, v l⟩ : Σ D, D ⟶ X)) (branchLetter_zero q hb rfl))
    fun _ hi ↦ sigma_branchLetter v q hb fun e ↦ hi (Fin.ext e)

end Words

section Moves

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [NeZero (n * R)]
  (z : Center C) (X X' : C) [ExactPairing X X']
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) (q : Q)
  (b : Fin (n * R) → Option V) (m : z.1 ⟶ T.mark q)

include hv

/-- The adjoint of the first collecting move sends the first branch word to the idle word. -/
private theorem arcOp_branchWord_collect (h : 2 ≤ n * R) (k : Fin (n * R - 1)) (hk : k.val = 0)
    (hb : IsPrefix (k + 2) b) :
    arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) 0 (moveGate v (.collect q h))†
        (m ≫ branchWord v q k b) = m ≫
      markWord (v ⟨.B0 q, ⟨fun _ ↦ b 0, trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.R, ⟨fun _ ↦ b i, trivial⟩⟩ := by
  obtain ⟨k, hk'⟩ := k
  obtain rfl : k = 0 := hk
  refine arcOp_markWord_zero z X X' _ _ _ _ _ _ ?_
    (fun i hi ↦ (branchUnit_of_gt v q (by simp only; omega)).symm) m
  refine (congrArg (fun f ↦ letterPair _ f ≫ _) (branchUnit_head v q hb rfl)).trans ?_
  exact letterPair_comp_dagger_moveGate_collect hv q h _ _

/-- The adjoint of a later collecting move takes the head one cell back. -/
private theorem arcOp_branchWord_extend (h : 2 ≤ n * R) (k k' : Fin (n * R - 1))
    (hk : k'.val = k.val + 1) (hb : IsPrefix (k' + 2) b) :
    arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) ((k + 1 : ℕ) : ℤ)
        (moveGate v (.extend q (k + 1) (by omega) (by omega)))† (m ≫ branchWord v q k' b) =
      m ≫ branchWord v q k b := by
  obtain ⟨k', hk'⟩ := k'
  obtain rfl : k' = k + 1 := hk
  have hb₀ : IsPrefix (k + 2) b := isPrefix_mono (by simp only; omega) hb
  refine arcOp_comp_markWord_unitPair z X X' _ _ _ (k + 1) (by omega) (by omega) _ _
    (fun r h₁ h₂ ↦ ?_) ?_ m
  · obtain hr | hr := Nat.eq_zero_or_pos r.val
    · rw [branchUnit_zero v q hr, branchUnit_zero v q hr]
    obtain hr' | hr' := lt_or_ge r.val (k.val + 1)
    · rw [branchUnit_of_lt v q hr hr', branchUnit_of_lt v q hr (by simp only; omega)]
    · rw [branchUnit_of_gt v q (by omega), branchUnit_of_gt v q (by simp only; omega)]
  · refine (congrArg₂ (fun f g ↦ letterPair f g ≫ _)
      (branchUnit_of_lt v q (by simp) (by simp)) (branchUnit_head v q hb rfl)).trans ?_
    refine .trans ?_ (congrArg₂ letterPair (branchUnit_head v q hb₀ rfl)
      (branchUnit_of_gt v q (by simp))).symm
    exact letterPair_comp_dagger_moveGate_extend hv q (k + 1) (by omega) (by omega)
      (fun t ↦ b (Fin.castLE (by omega) t)) (headPayload (k + 1 + 1) (by omega) (by omega) b hb).2
      (headPayload (k + 1) (by omega) (by omega) b hb₀).2

/-- The program gate acts on the last branch words by the matrix of the program. -/
private theorem arcOp_branchWord_program [Fintype Q] [DecidableEq V] (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (k : Fin (n * R - 1)) (hk : k.val + 2 = n * R)
    (t : Fin (n * R)) (hb : IsPrefix (n * R) b)
    [DecidablePred fun b' : Fin (n * R) → Option V ↦
      EuclideanSpace.single b' (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R)] :
    arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) ((n * R - 1 : ℕ) : ℤ)
        (sectorProgramGate v h K t) (m ≫ branchWord v q k b) =
      ∑ b' : Fin (n * R) → Option V,
        if EuclideanSpace.single b' (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) then
        (((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
          ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ)) (EuclideanSpace.single b' 1),
            K q ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
              (EuclideanSpace.single b 1))⟫_ℂ) •
          (m ≫ branchWord v q k b')
        else 0 := by
  have hN : k.val + 1 + 1 = n * R := hk
  have hbk : IsPrefix (k + 2) b := isPrefix_mono hk.le hb
  let β (y : Payload n R V (.G () (k + 1) (by omega) (by omega))) : Fin (n * R) → Option V :=
    fun a ↦ y.1 (Fin.cast hN.symm a)
  have hβ (y) : IsPrefix (k + 2) (β y) := by
    obtain ⟨s, x, hs⟩ := y.2
    exact ⟨s, x, fun t _ ↦ hs (Fin.cast hN.symm t)⟩
  refine (arcOp_comp_markWord_unitCell z X X' _ _ (sectorProgramGate v h K t)
    (fun y ↦ ((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
      ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ)) (EuclideanSpace.single (β y) 1),
        K q ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
          (EuclideanSpace.single b 1))⟫_ℂ) (n * R - 1) (by omega) (by omega) _
    (fun y ↦ branchUnit v q k (β y)) (fun y r hr ↦ ?_) ?_ m).trans ?_
  · obtain hr₀ | hr₀ := Nat.eq_zero_or_pos r.val
    · rw [branchUnit_zero v q hr₀, branchUnit_zero v q hr₀]
    · rw [branchUnit_of_lt v q hr₀ (by omega), branchUnit_of_lt v q hr₀ (by omega)]
  · refine (congrArg (· ≫ _) (branchUnit_head v q hbk (by simp only; omega))).trans ?_
    refine (letter_comp_sectorProgramGate hv h K t q (k + 1) _ _ hN _).trans ?_
    refine Finset.sum_congr rfl fun y _ ↦ congrArg (_ • ·) (congrArg (· ≫ _) ?_)
    exact (branchUnit_head v q (hβ y) (by simp only; omega)).symm
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun y _ ↦ β y) (fun y _ ↦ ?_) (fun y _ y' _ e ↦ ?_) (fun b' hb' ↦ ?_)
      fun y _ ↦ rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        single_mem_sparsePrefixSpace_iff.2 (isPrefix_mono hk.ge (hβ y))⟩
    · exact Subtype.ext (funext fun t ↦ congrFun e (Fin.cast hN t))
    · have hb₁ := single_mem_sparsePrefixSpace_iff.1 (Finset.mem_filter.1 hb').2
      exact ⟨headPayload (k + 1) (by omega) (by omega) b' (isPrefix_mono hk.le hb₁),
        Finset.mem_univ _, rfl⟩

end Moves

section Coordinates

variable {E F G : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup G] [Module ℂ G]

/-- The range of `id ⊗ f` depends only on the range of `f`. -/
private theorem range_lTensor_of_range_eq (f : F →ₗ[ℂ] G) {Y : Submodule ℂ G}
    (hf : LinearMap.range f = Y) :
    LinearMap.range (f.lTensor E) = LinearMap.range (Y.subtype.lTensor E) := by
  subst hf
  have e : f = (LinearMap.range f).subtype ∘ₗ f.rangeRestrict := rfl
  conv_lhs => rw [e, LinearMap.lTensor_comp]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (LinearMap.lTensor_surjective _ f.surjective_rangeRestrict))

/-- A bijection that preserves a subspace preserves its tensor product with `E`. -/
private theorem map_range_lTensor_subtype (A : F ≃ₗ[ℂ] F) (Y : Submodule ℂ F)
    (hA : ∀ y, A y ∈ Y ↔ y ∈ Y) :
    (LinearMap.range (Y.subtype.lTensor E)).map (A.toLinearMap.lTensor E) =
      LinearMap.range (Y.subtype.lTensor E) := by
  rw [← LinearMap.range_comp, ← LinearMap.lTensor_comp]
  refine range_lTensor_of_range_eq _ (Submodule.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩)
  · rintro ⟨x, rfl⟩
    exact (hA x).2 x.2
  · exact ⟨⟨A.symm y, (hA _).1 (by simpa using hy)⟩, by simp⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Coordinates of the branch sectors. -/
private theorem exists_branch_coordinates [NeZero (n * R)] (z : Center C) (hz : z.2.IsUnitary)
    (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) (q : Q)
    (j : Fin (n * R)) (k : Fin (n * R - 1))
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hA : ∀ y, A y ∈ sparsePrefixSpace n R V (k + 2) ↔ y ∈ sparsePrefixSpace n R V (k + 2)) :
    ∃ Θ : wordSector z a' X v (clockPathWord q j (.branch k)) ≃ₗᵢ[ℂ]
        ((sparsePrefixSpace n R V (k + 2)).subtype.lTensor (HomSpace z.1 a' (T.mark q))).range,
      ∀ b : Fin (n * R) → Option V, IsPrefix (k + 2) b → ∀ m : z.1 ⟶ T.mark q,
        ∃ x : wordSector z a' X v (clockPathWord q j (.branch k)),
          (x : RingSpace z a' X (n * R)) =
            (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ branchWord v q k b) ∧
          (Θ x : HomSpace z.1 a' (T.mark q) ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V)) =
            (m : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1) := by
  obtain ⟨B, hr, hB, -⟩ := exists_wordSector_relative_coordinates z hz a' X X' hv
    (S := {b : Fin (n * R) → Option V // IsPrefix (k + 2) b}) Subtype.val Subtype.val_injective
    (fun b ↦ branchLetter q k b.1 b.2) (branchLetter_injective q k)
    (fun b ↦ branchWord v q k b.1) (fun b ↦ exists_objectWord_eq_branchWord v q k b.1 b.2) j
    (clockPathWord q j (.branch k)) (fun μ ↦ by
      simp only [clockPathWord_rotate]
      exact forall_eq_branchLetter_iff q k μ)
  have hY : Submodule.span ℂ (Set.range fun b : {b : Fin (n * R) → Option V //
      IsPrefix (k + 2) b} ↦ EuclideanSpace.single b.1 (1 : ℂ)) = sparsePrefixSpace n R V (k + 2) :=
    congrArg (Submodule.span ℂ) (Set.ext fun y ↦
      ⟨fun ⟨b, hb⟩ ↦ ⟨b.1, hb.symm, b.2⟩, fun ⟨b, hb, h⟩ ↦ ⟨⟨b, h⟩, hb.symm⟩⟩)
  rw [hY] at hr
  let B' := (A.toLinearIsometry.lTensor (HomSpace z.1 a' (T.mark q))).comp B
  have hr' : LinearMap.range B'.toLinearMap = LinearMap.range
      ((sparsePrefixSpace n R V (k + 2)).subtype.lTensor (HomSpace z.1 a' (T.mark q))) := by
    refine (LinearMap.range_comp B.toLinearMap (A.toLinearIsometry.lTensor
      (HomSpace z.1 a' (T.mark q))).toLinearMap).trans ?_
    rw [hr]
    exact map_range_lTensor_subtype A.toLinearEquiv _ hA
  refine ⟨B'.equivRange.trans (LinearIsometryEquiv.ofEq _ _ hr'), fun b hb m ↦ ?_⟩
  obtain ⟨x, hx, hBx⟩ := hB ⟨b, hb⟩ m
  exact ⟨x, hx, congrArg (A.toLinearIsometry.lTensor (HomSpace z.1 a' (T.mark q))) hBx⟩

end Coordinates

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Fintype Q]
  (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
  [ExactPairing X X'] [IsStandard X X']
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)

include hz hv

open Classical in
/-- The branch words, read from the mark. The word `ω k b` has the first `k + 2` data of `b` in the
collecting head and the others in their cells. -/
theorem exists_branchWords [NeZero (n * R)] (h : 2 ≤ n * R) (q : Q) :
    ∃ ω : Fin (n * R - 1) → (Fin (n * R) → Option V) → (T.mark q ⟶ tensorPow X (n * R)),
      -- coordinates of the branch words
      (∀ (j : Fin (n * R)) (k : Fin (n * R - 1))
        (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (Fin (n * R) → Option V)),
        (∀ y, A y ∈ sparsePrefixSpace n R V (k + 2) ↔ y ∈ sparsePrefixSpace n R V (k + 2)) →
        ∃ Θ : wordSector z a' X v (clockPathWord q j (.branch k)) ≃ₗᵢ[ℂ]
            ((sparsePrefixSpace n R V (k + 2)).subtype.lTensor (HomSpace z.1 a' (T.mark q))).range,
          ∀ b : Fin (n * R) → Option V,
            EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (k + 2) →
            ∀ m : z.1 ⟶ T.mark q,
            ∃ x : wordSector z a' X v (clockPathWord q j (.branch k)),
              (x : RingSpace z a' X (n * R)) =
                (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω k b) ∧
              (Θ x : HomSpace z.1 a' (T.mark q) ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V)) =
                (m : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1)) ∧
      -- the first collecting move, back to the idle word
      (∀ k : Fin (n * R - 1), k.val = 0 → ∀ b : Fin (n * R) → Option V,
        EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (k + 2) → ∀ m : z.1 ⟶ T.mark q,
        arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) 0 (moveGate v (.collect q h))†
            (m ≫ ω k b) = m ≫
          markWord (v ⟨.B0 q, ⟨fun _ ↦ b 0, trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.R, ⟨fun _ ↦ b i, trivial⟩⟩) ∧
      -- the other collecting moves
      (∀ (k k' : Fin (n * R - 1)) (hk : k'.val = k.val + 1) (b : Fin (n * R) → Option V),
        EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (k' + 2) → ∀ m : z.1 ⟶ T.mark q,
        arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) ((k + 1 : ℕ) : ℤ)
            (moveGate v (.extend q (k + 1) (by omega) (by omega)))† (m ≫ ω k' b) = m ≫ ω k b) ∧
      -- the program on the final head
      ∀ (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
          EuclideanSpace ℂ (Fin (n * R) → Option V)) (k : Fin (n * R - 1)), k.val + 2 = n * R →
        ∀ (t : Fin (n * R)) (b : Fin (n * R) → Option V),
        EuclideanSpace.single b (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) → ∀ m : z.1 ⟶ T.mark q,
        arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) ((n * R - 1 : ℕ) : ℤ)
            (sectorProgramGate v h K t) (m ≫ ω k b) =
          ∑ b' : Fin (n * R) → Option V,
            if EuclideanSpace.single b' (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) then
            (((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
              ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
                  (EuclideanSpace.single b' 1),
                K q ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
                  (EuclideanSpace.single b 1))⟫_ℂ) •
              (m ≫ ω k b')
            else 0 := by
  refine ⟨fun k b ↦ branchWord v q k b, fun j k A hA ↦ ?_, fun k hk b hb m ↦ ?_,
    fun k k' hk b hb m ↦ ?_, fun K k hk t b hb m ↦ ?_⟩
  · obtain ⟨Θ, hΘ⟩ := exists_branch_coordinates z hz a' X X' hv q j k A hA
    exact ⟨Θ, fun b hb m ↦ hΘ b (single_mem_sparsePrefixSpace_iff.1 hb) m⟩
  · exact arcOp_branchWord_collect z X X' hv q b m h k hk (single_mem_sparsePrefixSpace_iff.1 hb)
  · exact arcOp_branchWord_extend z X X' hv q b m h k k' hk
      (single_mem_sparsePrefixSpace_iff.1 hb)
  · exact arcOp_branchWord_program z X X' hv q b m h K k hk t
      (single_mem_sparsePrefixSpace_iff.1 hb)

end CategoryTheory.Center
