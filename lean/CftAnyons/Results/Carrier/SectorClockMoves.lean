/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FinRotatePow
public import CftAnyons.Results.Carrier.SectorClockMoves.Core
public import CftAnyons.Results.Fusion.ObjectWordWindow

/-!
# The rows of the ring selector as isometries between word sectors

Module `sector-clock-moves`. A row of the ring selector reads the two cells of a clock move with the
letters of the source and of the target. For the three moves of the probe the gate of the move
carries the sector of the source word isometrically into the sector of the target word. For the two
collecting moves the target has fewer data, and the adjoint of the gate carries the sector of the
target isometrically into the sector of the source. The row measures the distance of the graph of
this isometry. The words need not be legal.

## Main results

* `CategoryTheory.Center.rowTarget_sub_rowSource_probe`: the moves of the probe.
* `CategoryTheory.Center.rowTarget_sub_rowSource_collect`: the collecting moves.
-/

@[expose] public section

universe v u

namespace CftAnyons

open UnitChart

section Data

variable {Q : Type*} {n R : ℕ} {V : Type*}

/-- The data determine the payloads of a pair of letters. -/
theorem pairData_injective {a b : ClockLetter Unit (n * R)} :
    (pairData : Payload n R V a × Payload n R V b → List (Option V)).Injective := by
  intro x y h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
  exact Prod.ext (Subtype.ext (List.ofFn_injective h₁)) (Subtype.ext (List.ofFn_injective h₂))

/-- For the moves of the probe the source and the target have the same data. -/
private theorem exists_pairData_probe {μ : ClockMove Q (n * R)} {q : Q}
    (hμ : μ = .emit q ∨ μ = .carry q ∨ μ = .absorb q) :
    (∀ x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget,
      ∃ y : Payload n R V μ.tgt.1.forget × Payload n R V μ.tgt.2.forget, pairData y = pairData x) ∧
    ∀ y : Payload n R V μ.tgt.1.forget × Payload n R V μ.tgt.2.forget,
      ∃ x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget,
        pairData y = pairData x := by
  rcases hμ with rfl | rfl | rfl <;>
    exact ⟨fun x ↦ ⟨(⟨x.1.1, trivial⟩, ⟨x.2.1, trivial⟩), rfl⟩,
      fun y ↦ ⟨(⟨y.1.1, trivial⟩, ⟨y.2.1, trivial⟩), rfl⟩⟩

/-- The last entry of the second list is split off, and the first list is empty. -/
theorem ofFn_append_ofFn {α : Type*} {m : ℕ} (f : Fin 0 → α) (g : Fin (m + 1) → α) :
    List.ofFn f ++ List.ofFn g =
      List.ofFn (fun t : Fin m ↦ g t.castSucc) ++ List.ofFn fun _ : Fin 1 ↦ g (Fin.last m) := by
  rw [List.ofFn_succ' g]
  simp

/-- For the collecting moves all data of the target are data of the source, since a prefix of a
sparse prefix is a sparse prefix. -/
private theorem exists_pairData_collect {μ : ClockMove Q (n * R)} {q : Q}
    (hμ : (∃ hn, μ = .collect q hn) ∨ ∃ i hi hn, μ = .extend q i hi hn)
    (y : Payload n R V μ.tgt.1.forget × Payload n R V μ.tgt.2.forget) :
    ∃ x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget,
      pairData y = pairData x := by
  rcases hμ with ⟨hn, rfl⟩ | ⟨i, hi, hn, rfl⟩
  · let g : Fin 2 → Option V := y.2.1
    exact ⟨(⟨fun t : Fin 1 ↦ g t.castSucc, trivial⟩, ⟨fun _ ↦ g (Fin.last 1), trivial⟩),
      ofFn_append_ofFn y.1.1 g⟩
  · let g : Fin (i + 1 + 1) → Option V := y.2.1
    obtain ⟨s, u, hg⟩ := y.2.2
    exact ⟨(⟨fun t : Fin (i + 1) ↦ g t.castSucc, s, u, fun t ↦ hg t.castSucc⟩,
      ⟨fun _ ↦ g (Fin.last _), trivial⟩), ofFn_append_ofFn y.1.1 g⟩

end Data

section Cells

variable {N : ℕ}

/-- The first cell after turning by `j`. -/
private theorem finRotate_zpow_zero (h : 2 + (N - 2) = N) (j : Fin N) :
    (finRotate N ^ ((j : ℕ) : ℤ)) (Fin.cast h (Fin.castAdd (N - 2) 0)) = j := by
  apply Fin.ext
  rw [zpow_natCast, val_finRotate_pow]
  simp [Nat.mod_eq_of_lt j.isLt]

/-- The second cell after turning by `j`. -/
private theorem finRotate_zpow_one (h : 2 + (N - 2) = N) (j : Fin N) :
    (finRotate N ^ ((j : ℕ) : ℤ)) (Fin.cast h (Fin.castAdd (N - 2) 1)) = finRotate N j := by
  apply Fin.ext
  rw [zpow_natCast, val_finRotate_pow, val_finRotate]
  simp [Nat.add_comm]

/-- A move does not change the letters outside its pair of cells. -/
private theorem MoveEdge.tgt_outside {Q : Type*} (h : 2 + (N - 2) = N) (e : MoveEdge Q N)
    (i : Fin (N - 2)) :
    e.tgt ((finRotate N ^ ((e.1.2.1 : ℕ) : ℤ)) (Fin.cast h (Fin.natAdd 2 i))) =
      e.src ((finRotate N ^ ((e.1.2.1 : ℕ) : ℤ)) (Fin.cast h (Fin.natAdd 2 i))) := by
  have h₀ : (finRotate N ^ ((e.1.2.1 : ℕ) : ℤ)) (Fin.cast h (Fin.natAdd 2 i)) ≠ e.1.2.1 := by
    conv_rhs => rw [← finRotate_zpow_zero h e.1.2.1]
    exact fun e' ↦ by simpa using congrArg Fin.val (Equiv.injective _ e')
  have h₁ : (finRotate N ^ ((e.1.2.1 : ℕ) : ℤ)) (Fin.cast h (Fin.natAdd 2 i)) ≠
      finRotate N e.1.2.1 := by
    conv_rhs => rw [← finRotate_zpow_one h e.1.2.1]
    exact fun e' ↦ by
      have := congrArg Fin.val (Equiv.injective _ e')
      simp at this
      omega
  rw [tgt, replacePair, Function.update_of_ne h₁, Function.update_of_ne h₀]
  rfl

end Cells

end CftAnyons

namespace CategoryTheory

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory

section Pairs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The pair of two letters is the word of length two, up to a unitor. -/
private theorem letterPair_eq_objectWord {A : Fin 2 → C} (v : ∀ i, A i ⟶ X) :
    letterPair (v 0) (v 1) = A 0 ◁ (ρ_ (A 1)).inv ≫ objectWord 2 v := by
  change v 0 ⊗ₘ (v 1 ≫ (ρ_ X).inv) = A 0 ◁ (ρ_ (A 1)).inv ≫ (v 0 ⊗ₘ (v 1 ⊗ₘ 𝟙 (𝟙_ C)))
  rw [whiskerLeft_comp_tensorHom, tensorHom_id, rightUnitor_inv_naturality]

variable [DaggerCategory C]

/-- The morphism of a collecting move is unitary. -/
private theorem TrialObjects.dagger_comp_move {Q : Type*} (T : TrialObjects C Q) {n : ℕ}
    {μ : ClockMove Q n} {q : Q}
    (hμ : (∃ hn, μ = .collect q hn) ∨ ∃ i hi hn, μ = .extend q i hi hn) :
    (T.move μ)† ≫ T.move μ = 𝟙 _ := by
  rcases hμ with ⟨hn, rfl⟩ | ⟨i, hi, hn, rfl⟩ <;>
    exact (congrArg (· ≫ 𝟙 _) (DaggerCategory.dagger_id _)).trans (Category.id_comp _)

variable [DaggerMonoidal C]

/-- The morphism of a clock move is an isometry. -/
private theorem TrialObjects.move_comp_dagger {Q : Type*} (T : TrialObjects C Q) {n : ℕ}
    (μ : ClockMove Q n) : T.move μ ≫ (T.move μ)† = 𝟙 _ := by
  cases μ with
  | emit q =>
    change ((ρ_ (T.mark q)).hom ≫ T.after q) ≫ ((ρ_ (T.mark q)).hom ≫ T.after q)† =
      𝟙 (T.mark q ⊗ 𝟙_ C)
    simp [reassoc_of% T.after_isometry q]
  | carry q =>
    change ((ρ_ (T.probe q)).hom ≫ (λ_ (T.probe q)).inv) ≫
      ((ρ_ (T.probe q)).hom ≫ (λ_ (T.probe q)).inv)† = 𝟙 (T.probe q ⊗ 𝟙_ C)
    simp
  | absorb q =>
    change ((λ_ (T.mark q)).hom ≫ T.before q) ≫ ((λ_ (T.mark q)).hom ≫ T.before q)† =
      𝟙 (𝟙_ C ⊗ T.mark q)
    simp [reassoc_of% T.before_isometry q]
  | collect q hn =>
    exact (congrArg (𝟙 _ ≫ ·) (DaggerCategory.dagger_id _)).trans (Category.id_comp _)
  | extend q i hi hn =>
    exact (congrArg (𝟙 _ ≫ ·) (DaggerCategory.dagger_id _)).trans (Category.id_comp _)

private theorem letterPair_comp_dagger {A B A' B' : C} (x : A ⟶ X) (y : B ⟶ X) (x' : A' ⟶ X)
    (y' : B' ⟶ X) : letterPair x y ≫ (letterPair x' y')† = (x ≫ x'†) ⊗ₘ (y ≫ y'†) := by
  change (x ⊗ₘ y ≫ (ρ_ X).inv : A ⊗ B ⟶ X ⊗ X ⊗ 𝟙_ C) ≫
    (x' ⊗ₘ y' ≫ (ρ_ X).inv : A' ⊗ B' ⟶ X ⊗ X ⊗ 𝟙_ C)† = _
  simp

variable [Preadditive C] [MonoidalPreadditive C]

/-- The pairs of letters with given clock letters are orthonormal copies. -/
theorem isObjectCopies_letterPair {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*}
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)
    (a b : ClockLetter Q (n * R)) :
    IsObjectCopies fun x : Payload n R V a.forget × Payload n R V b.forget ↦
      letterPair (v ⟨a, x.1⟩) (v ⟨b, x.2⟩) := by
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [letterPair_comp_dagger, hv.1, hv.1, id_tensorHom_id]
  · rw [letterPair_comp_dagger]
    by_cases h : x.1 = y.1
    · have h₂ : x.2 ≠ y.2 := fun h' ↦ hxy (Prod.ext h h')
      rw [hv.2 _ _ fun e ↦ h₂ (eq_of_heq (Sigma.mk.inj e).2)]
      simp [tensorHom_def]
    · rw [hv.2 _ _ fun e ↦ h (eq_of_heq (Sigma.mk.inj e).2)]
      simp [tensorHom_def]

end Pairs

namespace Center

section Sector

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The states of a word are the states with a pair of letters at the cells `j`, `j + 1` beside the
word of the other cells. -/
private theorem exists_eq_comp_objectWord_iff (z : Center C) (hz : z.2.IsUnitary) (X X' : C)
    [ExactPairing X X'] [IsStandard X X'] {m M : ℕ} [NeZero M] (h : 2 + m = M) (j : ℤ)
    {A : Fin M → C} (v : ∀ i, A i ⟶ X) (ψ : z.1 ⟶ tensorPow X M) :
    let l : Fin 2 → Fin M := fun i ↦ (finRotate M ^ j) (Fin.cast h (Fin.castAdd m i))
    let r : Fin m → Fin M := fun i ↦ (finRotate M ^ j) (Fin.cast h (Fin.natAdd 2 i))
    (∃ f : z.1 ⟶ wordObj M A, ψ = f ≫ objectWord M v) ↔
      ∃ f : z.1 ⟶ (A (l 0) ⊗ A (l 1)) ⊗ wordObj m fun i ↦ A (r i),
        ψ = (ringRotation z X X' M ^ j) ((f ≫ (letterPair (v (l 0)) (v (l 1)) ⊗ₘ
          objectWord m fun i ↦ v (r i))) ≫ (tensorPowIso X h).hom) := by
  intro l r
  obtain ⟨Ψ, -, hΨ⟩ := exists_objectWord_window z hz h j A
  let κ : A (l 0) ⊗ A (l 1) ≅ wordObj 2 fun i ↦ A (l i) := whiskerLeftIso _ (ρ_ (A (l 1))).symm
  have hκ : letterPair (v (l 0)) (v (l 1)) = κ.hom ≫ objectWord 2 fun i ↦ v (l i) :=
    letterPair_eq_objectWord fun i ↦ v (l i)
  have key (f : z.1 ⟶ (A (l 0) ⊗ A (l 1)) ⊗ wordObj m fun i ↦ A (r i)) :
      (f ≫ (letterPair (v (l 0)) (v (l 1)) ⊗ₘ objectWord m fun i ↦ v (r i))) ≫
        (tensorPowIso X h).hom = (f ≫ κ.hom ▷ _) ≫ ((objectWord 2 fun i ↦ v (l i)) ⊗ₘ
          objectWord m fun i ↦ v (r i)) ≫ (tensorPowIso X h).hom := by
    rw [hκ, Category.assoc, Category.assoc, whiskerRight_comp_tensorHom_assoc]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨Ψ f ≫ κ.inv ▷ _, ?_⟩
    rw [key, hΨ X X' v f, Category.assoc (Ψ f), inv_hom_whiskerRight, Category.comp_id]
  · rintro ⟨f, rfl⟩
    refine ⟨Ψ.symm (f ≫ κ.hom ▷ _), ?_⟩
    rw [key, hΨ X X' v, LinearEquiv.apply_symm_apply]

variable (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
  [ExactPairing X X'] [IsStandard X X'] {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*}
  [Fintype V] (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)

omit [Fintype V] in
include hz in
/-- The sector of a word is spanned by the states with a pair of letters at the cells `j`, `j + 1`
beside a word of the other cells. -/
private theorem wordSector_eq_span (h : 2 + (n * R - 2) = n * R) [NeZero (n * R)] (j : ℤ)
    {w : Fin (n * R) → ClockLetter Q (n * R)} {s₀ s₁ : ClockLetter Q (n * R)}
    {o : Fin (n * R - 2) → ClockLetter Q (n * R)}
    (h₀ : w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.castAdd (n * R - 2) 0))) = s₀)
    (h₁ : w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.castAdd (n * R - 2) 1))) = s₁)
    (ho : ∀ i, w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.natAdd 2 i))) = o i) :
    wordSector z a' X v w = Submodule.span ℂ {ψ : RingSpace z a' X (n * R) |
      ∃ (x : Payload n R V s₀.forget × Payload n R V s₁.forget)
        (c : ∀ i, Payload n R V (o i).forget)
        (f : z.1 ⟶ (T.obj s₀ ⊗ T.obj s₁) ⊗ wordObj (n * R - 2) fun i ↦ T.obj (o i)),
        ψ = (ringRotation z X X' (n * R) ^ j)
          ((f ≫ (letterPair (v ⟨s₀, x.1⟩) (v ⟨s₁, x.2⟩) ⊗ₘ
            objectWord (n * R - 2) fun i ↦ v ⟨o i, c i⟩)) ≫ (tensorPowIso X h).hom)} := by
  obtain rfl := funext ho
  subst h₀ h₁
  let e : Fin 2 ⊕ Fin (n * R - 2) ≃ Fin (n * R) :=
    (finSumFinEquiv.trans (finCongr h)).trans (finRotate (n * R) ^ j)
  refine congrArg (Submodule.span ℂ) (Set.ext fun ψ ↦ ⟨?_, ?_⟩)
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf⟩ := (exists_eq_comp_objectWord_iff z hz X X' h j (fun i ↦ v ⟨w i, x i⟩) ψ).1 hx
    exact ⟨(x _, x _), fun i ↦ x _, f, hf⟩
  · rintro ⟨⟨x₀, x₁⟩, c, f, hf⟩
    let g : ∀ i, Payload n R V (w (e i)).forget :=
      Sum.rec (Fin.cases x₀ (Fin.cases x₁ fun i ↦ i.elim0)) c
    obtain ⟨y, hy⟩ : ∃ y : ∀ i, Payload n R V (w i).forget, ∀ i, y (e i) = g i :=
      ⟨Equiv.piCongrLeft (fun i ↦ Payload n R V (w i).forget) e g,
        Equiv.piCongrLeft_apply_apply (fun i ↦ Payload n R V (w i).forget) e g⟩
    obtain rfl : y _ = x₀ := hy (.inl 0)
    obtain rfl : y _ = x₁ := hy (.inl 1)
    obtain rfl : (fun i ↦ y _) = c := funext fun i ↦ hy (.inr i)
    exact ⟨y, (exists_eq_comp_objectWord_iff z hz X X' h j (fun i ↦ v ⟨w i, y i⟩) ψ).2 ⟨f, hf⟩⟩

omit [IsStandard X X'] in
/-- The square of the norm of a row is the sum over the data of the source. -/
private theorem norm_sq_rowTarget_sub_rowSource (h : 2 ≤ n * R) (e : MoveEdge Q (n * R))
    (ψ : wordSector z a' X v e.src) (φ : wordSector z a' X v e.tgt) (t : ℂ) :
    ‖rowTarget z a' X X' v h e φ - t • rowSource z a' X X' v h e ψ‖ ^ 2 =
      ∑ x, ‖(rowTarget z a' X X' v h e φ) x - t • (rowSource z a' X X' v h e ψ) x‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

omit [Fintype V] in
include hz in
/-- The sectors of the source and of the target of a move edge, by the pair of letters of the
move. -/
private theorem wordSector_edge (h : 2 ≤ n * R) (e : MoveEdge Q (n * R)) :
    let r (i : Fin (n * R - 2)) : Fin (n * R) := (finRotate (n * R) ^ ((e.1.2.1 : ℕ) : ℤ))
      (Fin.cast (show 2 + (n * R - 2) = n * R by omega) (Fin.natAdd 2 i))
    let S (μ : ClockLetter Q (n * R) × ClockLetter Q (n * R)) :
        Submodule ℂ (RingSpace z a' X (n * R)) := Submodule.span ℂ {ψ |
      ∃ (x : Payload n R V μ.1.forget × Payload n R V μ.2.forget)
        (c : ∀ i, Payload n R V (e.src (r i)).forget)
        (f : z.1 ⟶ (T.obj μ.1 ⊗ T.obj μ.2) ⊗ wordObj (n * R - 2) fun i ↦ T.obj (e.src (r i))),
        ψ = (ringRotation z X X' (n * R) ^ ((e.1.2.1 : ℕ) : ℤ))
          ((f ≫ (letterPair (v ⟨μ.1, x.1⟩) (v ⟨μ.2, x.2⟩) ⊗ₘ
            objectWord (n * R - 2) fun i ↦ v ⟨e.src (r i), c i⟩)) ≫
              (tensorPowIso X (show 2 + (n * R - 2) = n * R by omega)).hom)}
    wordSector z a' X v e.src = S e.kind.src ∧ wordSector z a' X v e.tgt = S e.kind.tgt := by
  intro r S
  have : NeZero (n * R) := ⟨by omega⟩
  have hN : 2 + (n * R - 2) = n * R := by omega
  constructor
  · refine wordSector_eq_span z hz a' X X' v hN _ ?_ ?_ fun i ↦ rfl
    · rw [finRotate_zpow_zero, e.kind_src]
    · rw [finRotate_zpow_one, e.kind_src]
  · refine wordSector_eq_span z hz a' X X' v hN _ ?_ ?_ (e.tgt_outside hN)
    · rw [finRotate_zpow_zero, e.kind_tgt, ← e.tgt_pair]
    · rw [finRotate_zpow_one, e.kind_tgt, ← e.tgt_pair]

end Sector

/-- The rows of the three moves of the probe. The gate of the move, applied at the cell of the edge,
is an isometry `G` from the sector of the source word to the sector of the target word, and the row
of a pair of states has the norm of `φ - t G ψ`. `module: sector-clock-moves.rows_probe` -/
theorem rowTarget_sub_rowSource_probe {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) (h : 2 ≤ n * R)
    (e : MoveEdge Q (n * R)) (q : Q)
    (he : e.kind = .emit q ∨ e.kind = .carry q ∨ e.kind = .absorb q) :
    ∃ G : wordSector z a' X v e.src →ₗᵢ[ℂ] wordSector z a' X v e.tgt,
      (∀ ψ, (G ψ : RingSpace z a' X (n * R)) =
        arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (e.1.2.1 : ℕ) (moveGate v e.kind)
          (ψ : RingSpace z a' X (n * R))) ∧
      ∀ ψ φ (t : ℂ), ‖rowTarget z a' X X' v h e φ - t • rowSource z a' X X' v h e ψ‖ =
        ‖φ - t • G ψ‖ := by
  obtain ⟨hK, hK'⟩ := wordSector_edge z hz a' X X' v h e
  obtain ⟨hdd', hd'd⟩ := exists_pairData_probe (V := V) he
  classical
  refine (exists_isometry_of_matching z a' X X' h _ _ _ hz hK hK'
    (isObjectCopies_letterPair hv _ _) (isObjectCopies_letterPair hv _ _)
    (T.move_comp_dagger e.kind) pairData_injective pairData_injective hdd'
    hd'd).imp fun G hG ↦ ⟨hG.1, fun ψ φ t ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
  rw [norm_sq_rowTarget_sub_rowSource]
  exact hG.2 ψ φ t

/-- The rows of the two collecting moves. The adjoint of the gate of the move, applied at the cell
of the edge, is an isometry `G` from the sector of the target word to the sector of the source word,
and the row of a pair of states has the norm of `G φ - t ψ`.
`module: sector-clock-moves.rows_collect` -/
theorem rowTarget_sub_rowSource_collect {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) (h : 2 ≤ n * R)
    (e : MoveEdge Q (n * R)) (q : Q)
    (he : (∃ hn, e.kind = .collect q hn) ∨ ∃ i hi hn, e.kind = .extend q i hi hn) :
    ∃ G : wordSector z a' X v e.tgt →ₗᵢ[ℂ] wordSector z a' X v e.src,
      (∀ φ, (G φ : RingSpace z a' X (n * R)) =
        arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (e.1.2.1 : ℕ) (moveGate v e.kind)†
          (φ : RingSpace z a' X (n * R))) ∧
      ∀ ψ φ (t : ℂ), ‖rowTarget z a' X X' v h e φ - t • rowSource z a' X X' v h e ψ‖ =
        ‖G φ - t • ψ‖ := by
  obtain ⟨hK, hK'⟩ := wordSector_edge z hz a' X X' v h e
  classical
  refine (exists_isometry_of_matching_dagger z a' X X' h _ _ _ hz hK hK'
    (isObjectCopies_letterPair hv _ _) (isObjectCopies_letterPair hv _ _)
    (T.move_comp_dagger e.kind) pairData_injective pairData_injective (T.dagger_comp_move he)
    (exists_pairData_collect he)).imp fun G hG ↦
      ⟨hG.1, fun ψ φ t ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
  rw [norm_sq_rowTarget_sub_rowSource]
  exact hG.2 ψ φ t

end Center

end CategoryTheory
