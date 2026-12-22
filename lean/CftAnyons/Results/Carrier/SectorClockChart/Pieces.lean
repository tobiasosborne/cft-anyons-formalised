/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SectorClockMoves
public import CftAnyons.Results.Carrier.UnitChart
public import CftAnyons.Results.Fusion.RingLocality

/-!
# Gates, arcs and edges for the path chart of a charged mark

Module `sector-clock-chart`, the self-contained steps. The gates of the clock moves, the hop gate
and the program gate act on letters by one term or by the matrix of the program. An operator on an
arc replaces the letters of the arc. A word on the ring and an operator on an arc are turned by the
rotation of the ring. The cyclic shift of the sparse code is extended to all data. The edges between
the path words are of the five kinds, at the cell of the moving letter.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace

section Match

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C] {W P P' : C}
  {S S' D : Type*} [Fintype S] [Fintype S'] [DecidableEq D] {p : S → (P ⟶ W)}
  {p' : S' → (P' ⟶ W)} {k : P ⟶ P'} {d : S → D} {d' : S' → D}

/-- If the data determine the copy of the target, the gate of a matching has one term on a copy. -/
private theorem copy_comp_matchGate_of_eq (hp : IsObjectCopies p) (hd' : d'.Injective) {x : S}
    {y : S'} (hxy : d' y = d x) : p x ≫ matchGate p p' k d d' = k ≫ p' y := by
  rw [copy_comp_matchGate hp, Finset.sum_eq_single y
    (fun y' _ hy ↦ ite_eq_right fun e ↦ hy (hd' (e.trans hxy.symm))) (by simp), ite_eq_left hxy]

end Match

section Gates

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}

/-- The gate of the emission on a pair of letters. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_moveGate_emit (hv : IsObjectCopies v) (q : Q) (d d' : Option V) :
    letterPair (v ⟨.B0 q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.R, ⟨fun _ ↦ d', trivial⟩⟩) ≫
        moveGate v (.emit q) =
      ((ρ_ (T.mark q)).hom ≫ T.after q) ≫
        letterPair (v ⟨.A q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ d', trivial⟩⟩) := by
  classical
  exact copy_comp_matchGate_of_eq (isObjectCopies_letterPair hv _ _) pairData_injective
    (k := T.move (ClockMove.emit (n := n * R) q)) (d := pairData)
    (x := (⟨fun _ ↦ d, trivial⟩, ⟨fun _ ↦ d', trivial⟩))
    (y := (⟨fun _ ↦ d, trivial⟩, ⟨fun _ ↦ d', trivial⟩)) rfl

/-- The gate of a step of the probe on a pair of letters. The head leaves its datum behind and takes
the next one. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_moveGate_carry (hv : IsObjectCopies v) (q : Q) (d d' : Option V) :
    letterPair (v ⟨.H q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.R, ⟨fun _ ↦ d', trivial⟩⟩) ≫
        moveGate v (.carry q) =
      ((ρ_ (T.probe q)).hom ≫ (λ_ (T.probe q)).inv) ≫
        letterPair (v ⟨.L q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ d', trivial⟩⟩) := by
  classical
  exact copy_comp_matchGate_of_eq (isObjectCopies_letterPair hv _ _) pairData_injective
    (k := T.move (ClockMove.carry (n := n * R) q)) (d := pairData)
    (x := (⟨fun _ ↦ d, trivial⟩, ⟨fun _ ↦ d', trivial⟩))
    (y := (⟨fun _ ↦ d, trivial⟩, ⟨fun _ ↦ d', trivial⟩)) rfl

/-- The gate of the absorption on a pair of letters. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_moveGate_absorb (hv : IsObjectCopies v) (q : Q) (d d' : Option V) :
    letterPair (v ⟨.L q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.B1 q, ⟨fun _ ↦ d', trivial⟩⟩) ≫
        moveGate v (.absorb q) =
      ((λ_ (T.mark q)).hom ≫ T.before q) ≫
        letterPair (v ⟨.H q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.A q, ⟨fun _ ↦ d', trivial⟩⟩) := by
  classical
  exact copy_comp_matchGate_of_eq (isObjectCopies_letterPair hv _ _) pairData_injective
    (k := T.move (ClockMove.absorb (n := n * R) q)) (d := pairData)
    (x := (⟨fun _ ↦ d, trivial⟩, ⟨fun _ ↦ d', trivial⟩))
    (y := (⟨fun _ ↦ d, trivial⟩, ⟨fun _ ↦ d', trivial⟩)) rfl

/-- The adjoint of the gate that starts to collect, on a pair of letters. The two data of the head
go back to the mark and to the unit letter. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_dagger_moveGate_collect (hv : IsObjectCopies v) (q : Q) (hn : 2 ≤ n * R)
    (g : Fin 2 → Option V)
    (hg : ∃ (s : Fin R) (u : Fin n → V), ∀ t, g t = sparseWord s u (Fin.castLE hn t)) :
    (letterPair (v ⟨.P q, ⟨Fin.elim0, trivial⟩⟩) (v ⟨.G q 1 le_rfl hn, ⟨g, hg⟩⟩) ≫
        (moveGate v (.collect q hn))† : T.mark q ⊗ 𝟙_ C ⟶ tensorPow X 2) =
      letterPair (v ⟨.B0 q, ⟨fun _ ↦ g 0, trivial⟩⟩) (v ⟨.R, ⟨fun _ ↦ g 1, trivial⟩⟩) := by
  classical
  let p (x : Payload n R V (.B0 ()) × Payload n R V .R) : T.mark q ⊗ 𝟙_ C ⟶ tensorPow X 2 :=
    letterPair (v ⟨.B0 q, x.1⟩) (v ⟨.R, x.2⟩)
  let p' (y : Payload n R V (.P ()) × Payload n R V (.G () 1 le_rfl hn)) :
      T.mark q ⊗ 𝟙_ C ⟶ tensorPow X 2 :=
    letterPair (v ⟨.P q, y.1⟩) (v ⟨.G q 1 le_rfl hn, y.2⟩)
  have e : moveGate v (.collect q hn) =
      matchGate p p' (𝟙 (T.mark q ⊗ 𝟙_ C)) pairData pairData := rfl
  have hp : IsObjectCopies p := isObjectCopies_letterPair hv (.B0 q) .R
  have hp' : IsObjectCopies p' :=
    isObjectCopies_letterPair hv (.P q) (.G q 1 le_rfl hn)
  rw [e, dagger_matchGate]
  refine (copy_comp_matchGate_of_eq hp' pairData_injective (x := (⟨Fin.elim0, trivial⟩, ⟨g, hg⟩))
    (y := (⟨fun _ ↦ g 0, trivial⟩, ⟨fun _ ↦ g (Fin.last _), trivial⟩)) ?_).trans ?_
  · exact (ofFn_append_ofFn Fin.elim0 g).symm
  · rw [DaggerCategory.dagger_id, Category.id_comp]
    rfl

/-- The adjoint of the gate that moves the collecting head, on a pair of letters. The last datum of
the head goes back to the unit letter. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_dagger_moveGate_extend (hv : IsObjectCopies v) (q : Q) (i : ℕ) (hi : 1 ≤ i)
    (hn : i + 2 ≤ n * R) (g : Fin (i + 1 + 1) → Option V)
    (hg : ∃ (s : Fin R) (u : Fin n → V), ∀ t, g t = sparseWord s u (Fin.castLE hn t))
    (hg' : ∃ (s : Fin R) (u : Fin n → V), ∀ t : Fin (i + 1), g t.castSucc =
      sparseWord s u (Fin.castLE (by omega) t)) :
    (letterPair (v ⟨.D q i hi hn, ⟨Fin.elim0, trivial⟩⟩)
        (v ⟨.G q (i + 1) (by omega) hn, ⟨g, hg⟩⟩) ≫
          (moveGate v (.extend q i hi hn))† : 𝟙_ C ⊗ 𝟙_ C ⟶ tensorPow X 2) =
      letterPair (v ⟨.G q i hi (by omega), ⟨fun t ↦ g t.castSucc, hg'⟩⟩)
        (v ⟨.R, ⟨fun _ ↦ g (Fin.last _), trivial⟩⟩) := by
  classical
  let p (x : Payload n R V (.G () i hi (by omega)) × Payload n R V .R) :
      𝟙_ C ⊗ 𝟙_ C ⟶ tensorPow X 2 :=
    letterPair (v ⟨.G q i hi (by omega), x.1⟩) (v ⟨.R, x.2⟩)
  let p' (y : Payload n R V (.D () i hi hn) × Payload n R V (.G () (i + 1) (by omega) hn)) :
      𝟙_ C ⊗ 𝟙_ C ⟶ tensorPow X 2 :=
    letterPair (v ⟨.D q i hi hn, y.1⟩) (v ⟨.G q (i + 1) (by omega) hn, y.2⟩)
  have e : moveGate v (.extend q i hi hn) =
      matchGate p p' (𝟙 (𝟙_ C ⊗ 𝟙_ C)) pairData pairData := rfl
  have hp : IsObjectCopies p := isObjectCopies_letterPair hv (.G q i hi (by omega)) .R
  have hp' : IsObjectCopies p' :=
    isObjectCopies_letterPair hv (.D q i hi hn) (.G q (i + 1) (by omega) hn)
  rw [e, dagger_matchGate]
  let x : Payload n R V (.D () i hi hn) × Payload n R V (.G () (i + 1) (by omega) hn) :=
    (⟨Fin.elim0, trivial⟩, ⟨g, hg⟩)
  let y : Payload n R V (.G () i hi (by omega)) × Payload n R V .R :=
    (⟨fun t : Fin (i + 1) ↦ g t.castSucc, hg'⟩, ⟨fun _ ↦ g (Fin.last _), trivial⟩)
  refine (copy_comp_matchGate_of_eq hp' pairData_injective (x := x) (y := y) ?_).trans ?_
  · exact (ofFn_append_ofFn Fin.elim0 g).symm
  · rw [DaggerCategory.dagger_id, Category.id_comp]
    rfl

/-- The hop gate on a pair of letters. `module: sector-clock-chart.chart` -/
theorem letterPair_comp_hopGate (hv : IsObjectCopies v) (q : Q) (d d' : Option V) :
    letterPair (v ⟨.B0 q, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.R, ⟨fun _ ↦ d', trivial⟩⟩) ≫ hopGate v q =
      ((ρ_ (T.mark q)).hom ≫ (λ_ (T.mark q)).inv) ≫
        letterPair (v ⟨.R, ⟨fun _ ↦ d, trivial⟩⟩) (v ⟨.B0 q, ⟨fun _ ↦ d', trivial⟩⟩) := by
  classical
  let x : Payload n R V (.B0 ()) × Payload n R V .R := (⟨fun _ ↦ d, trivial⟩, ⟨fun _ ↦ d', trivial⟩)
  let y : Payload n R V .R × Payload n R V (.B0 ()) := (⟨fun _ ↦ d, trivial⟩, ⟨fun _ ↦ d', trivial⟩)
  let p (x : Payload n R V (.B0 ()) × Payload n R V .R) : T.mark q ⊗ 𝟙_ C ⟶ tensorPow X 2 :=
    letterPair (v ⟨.B0 q, x.1⟩) (v ⟨.R, x.2⟩)
  let p' (y : Payload n R V .R × Payload n R V (.B0 ())) : 𝟙_ C ⊗ T.mark q ⟶ tensorPow X 2 :=
    letterPair (v ⟨.R, y.1⟩) (v ⟨.B0 q, y.2⟩)
  have e : hopGate v q =
      matchGate p p' ((ρ_ (T.mark q)).hom ≫ (λ_ (T.mark q)).inv) pairData pairData := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [eq_comm (a := pairData x)]
    exact congrArg (ite _ · _) (congrArg _ (Category.assoc _ _ _).symm)
  rw [e]
  exact copy_comp_matchGate_of_eq (p := p) (p' := p')
    (isObjectCopies_letterPair hv (.B0 q) .R) pairData_injective (x := x) (y := y) rfl

/-- The program gate on a final head, whose index is `n * R - 1`: the matrix of the operator of the
trial between the stored data, turned to their order on the ring.
`module: sector-clock-chart.chart` -/
theorem letter_comp_sectorProgramGate [Fintype Q] [DecidableEq V] (hv : IsObjectCopies v)
    (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) (q : Q) (i : ℕ) (hi : 1 ≤ i)
    (hi' : i + 1 ≤ n * R) (hN : i + 1 = n * R) (x : Payload n R V (.G () i hi hi')) :
    (v ⟨.G q i hi hi', x⟩ : 𝟙_ C ⟶ X) ≫ (ρ_ X).inv ≫ sectorProgramGate v h K t =
      ∑ y : Payload n R V (.G () i hi hi'),
        (((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
          ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
              (EuclideanSpace.single (fun a ↦ y.1 (Fin.cast hN.symm a)) 1),
            K q ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
              (EuclideanSpace.single (fun a ↦ x.1 (Fin.cast hN.symm a)) 1))⟫_ℂ) •
          ((v ⟨.G q i hi hi', y⟩ : 𝟙_ C ⟶ X) ≫ (ρ_ X).inv) := by
  sorry

/-- The program gate vanishes on every letter that is not a final head.
`module: sector-clock-chart.chart` -/
theorem letter_comp_sectorProgramGate_eq_zero [Fintype Q] [DecidableEq V] (hv : IsObjectCopies v)
    (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) (l : SectorLetter Q n R V)
    (hl : ∀ q i hi hi', i + 1 = n * R → l.1 ≠ .G q i hi hi') :
    v l ≫ (ρ_ X).inv ≫ sectorProgramGate v h K t = 0 := by
  sorry

end Gates

section Cells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {b X : C}

/-- A family is put together from its values on the first `k` and the last `n` cells. -/
private theorem append_cells {α : Type*} {k n N : ℕ} (h : k + n = N) (w : Fin N → α) :
    Fin.append (fun a ↦ w (Fin.cast h (Fin.castAdd n a)))
      (fun a ↦ w (Fin.cast h (Fin.natAdd k a))) ∘ Fin.cast h.symm = w := by
  subst h
  funext a
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) a <;> simp

/-- A word of unit letters, cut in two. -/
private theorem unitWord_cut {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) {k n N : ℕ} (h : k + n = N)
    (w : Fin N → ι) :
    unitWord v N w = (λ_ (𝟙_ C)).inv ≫ (unitWord v k (fun a ↦ w (Fin.cast h (Fin.castAdd n a))) ⊗ₘ
      unitWord v n fun a ↦ w (Fin.cast h (Fin.natAdd k a))) ≫ (tensorPowIso X h).hom := by
  rw [unitWord_append, append_cells]

/-- A word with a mark, cut behind the mark. -/
private theorem markWord_cut_mark {ι : Type*} (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) {k n N : ℕ}
    (h : k + n = N) (j : Fin k) (w : Fin N → ι) :
    markWord c v N (Fin.cast h (Fin.castAdd n j)) w = (ρ_ b).inv ≫
      (markWord c v k j (fun a ↦ w (Fin.cast h (Fin.castAdd n a))) ⊗ₘ
        unitWord v n fun a ↦ w (Fin.cast h (Fin.natAdd k a))) ≫ (tensorPowIso X h).hom := by
  rw [markWord_append_mark, append_cells]

/-- A word with a mark, cut before the mark. -/
private theorem markWord_cut_unit {ι : Type*} (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) {k n N : ℕ}
    (h : k + n = N) (j : Fin n) (w : Fin N → ι) :
    markWord c v N (Fin.cast h (Fin.natAdd k j)) w = (λ_ b).inv ≫
      (unitWord v k (fun a ↦ w (Fin.cast h (Fin.castAdd n a))) ⊗ₘ
        markWord c v n j fun a ↦ w (Fin.cast h (Fin.natAdd k a))) ≫ (tensorPowIso X h).hom := by
  rw [markWord_append_unit, append_cells]

/-- The word of two unit letters is a pair of letters. -/
private theorem unitWord_two {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) (w : Fin 2 → ι) :
    unitWord v 2 w = (λ_ (𝟙_ C)).inv ≫ letterPair (v (w 0)) (v (w 1)) := by
  rw [unitWord_succ, unitWord_one]
  rfl

/-- The operator `S` on the last `n` of `l + n` cells. -/
private abbrev tailOp {l n N : ℕ} (h : l + n = N) (S : tensorPow X n ⟶ tensorPow X n) :
    tensorPow X N ⟶ tensorPow X N :=
  (tensorPowIso X h).inv ≫ tensorPow X l ◁ S ≫ (tensorPowIso X h).hom

/-- The operator `T` on the first `k` of `k + p` cells. -/
private abbrev headOp {k p N : ℕ} (h : k + p = N) (T : tensorPow X k ⟶ tensorPow X k) :
    tensorPow X N ⟶ tensorPow X N :=
  (tensorPowIso X h).inv ≫ T ▷ tensorPow X p ≫ (tensorPowIso X h).hom

/-- An operator placed after `l + 1` cells is one placed after `l` cells, behind one cell. -/
private theorem tailOp_succ {l n N : ℕ} (h : l + 1 + n = N + 1) (h' : l + n = N)
    (S : tensorPow X n ⟶ tensorPow X n) : tailOp h S = X ◁ tailOp h' S := by
  have key {L Q D : C} (i : L ⊗ Q ≅ D) (S : Q ⟶ Q) :
      (α_ X L Q ≪≫ whiskerLeftIso X i).inv ≫ (X ⊗ L) ◁ S ≫
        (α_ X L Q ≪≫ whiskerLeftIso X i).hom = X ◁ (i.inv ≫ L ◁ S ≫ i.hom) := by simp
  exact key (tensorPowIso X h') S

/-- An operator that exchanges the charged letter and a unit letter, and may change the charged
letter, moves the mark by one cell. -/
private theorem markWord_castSucc_comp_tailOp {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) (γ γ' : b ⟶ X)
    {T : tensorPow X 2 ⟶ tensorPow X 2} {r l : ι}
    (hT : (ρ_ b).inv ≫ letterPair γ (v r) ≫ T = (λ_ b).inv ≫ letterPair (v l) γ') {M p : ℕ}
    (y : Fin M) (h : y + (2 + p) = M + 1) (w : Fin (M + 1) → ι) (hw : w y.succ = r) :
    markWord γ v (M + 1) y.castSucc w ≫ tailOp h (headOp rfl T) =
      markWord γ' v (M + 1) y.succ (Function.update w y.castSucc l) := by
  have e₀ : y.castSucc = Fin.cast h (Fin.natAdd y (Fin.cast rfl (Fin.castAdd p (0 : Fin 2)))) :=
    Fin.ext (by simp)
  have e₁ : y.succ = Fin.cast h (Fin.natAdd y (Fin.cast rfl (Fin.castAdd p (1 : Fin 2)))) :=
    Fin.ext (by simp)
  have h₀ (s : Fin 2 → ι) : markWord γ v 2 0 s = (ρ_ b).inv ≫ letterPair γ (v (s 1)) := by
    rw [markWord_zero, unitWord_one]
    rfl
  have h₁ (s : Fin 2 → ι) : markWord γ' v 2 1 s = (λ_ b).inv ≫ letterPair (v (s 0)) γ' := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, markWord_succ, markWord_one]
    rfl
  have hu (a : Fin y) : Function.update w y.castSucc l (Fin.cast h (Fin.castAdd (2 + p) a)) =
      w (Fin.cast h (Fin.castAdd (2 + p) a)) :=
    Function.update_of_ne (fun e ↦ by have := congrArg Fin.val e; simp at this; omega) _ _
  have hr (a : Fin p) : Function.update w y.castSucc l
      (Fin.cast h (Fin.natAdd y (Fin.cast rfl (Fin.natAdd 2 a)))) =
      w (Fin.cast h (Fin.natAdd y (Fin.cast rfl (Fin.natAdd 2 a)))) :=
    Function.update_of_ne (fun e ↦ by have := congrArg Fin.val e; simp at this) _ _
  have hl : Function.update w y.castSucc l
      (Fin.cast h (Fin.natAdd y (Fin.cast rfl (Fin.castAdd p (0 : Fin 2))))) = l := by
    rw [← e₀, Function.update_self]
  rw [e₁] at hw
  rw [e₁]
  conv_lhs => rw [e₀]
  rw [markWord_cut_unit γ v h, markWord_cut_unit γ' v h, markWord_cut_mark γ v rfl,
    markWord_cut_mark γ' v rfl, h₀, h₁]
  simp only [hu, hr, hl, hw]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_whiskerLeft_assoc,
    tensorHom_comp_whiskerRight_assoc, hT]

end Cells

section Unit

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {b X : C} {ι κ : Type*} [Fintype κ]

/-- An operator on the first cells of a word of unit letters. -/
private theorem unitWord_comp_headOp (v : ι → (𝟙_ C ⟶ X)) {k p N : ℕ} (h : k + p = N)
    {T : tensorPow X k ⟶ tensorPow X k} (t : κ → ℂ) (w : Fin N → ι) (w' : κ → Fin N → ι)
    (hw : ∀ η a, w' η (Fin.cast h (Fin.natAdd k a)) = w (Fin.cast h (Fin.natAdd k a)))
    (hT : unitWord v k (fun a ↦ w (Fin.cast h (Fin.castAdd p a))) ≫ T =
      ∑ η, t η • unitWord v k fun a ↦ w' η (Fin.cast h (Fin.castAdd p a))) :
    unitWord v N w ≫ headOp h T = ∑ η, t η • unitWord v N (w' η) := by
  simp only [unitWord_cut v h, hw, Category.assoc, Iso.hom_inv_id_assoc,
    tensorHom_comp_whiskerRight_assoc, hT, sum_tensor, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- An operator on the last cells of a word with the mark before them. -/
private theorem markWord_comp_tailOp (c : b ⟶ X) (v : ι → (𝟙_ C ⟶ X)) {l n N : ℕ} (h : l + n = N)
    (j : Fin l) {S : tensorPow X n ⟶ tensorPow X n} (t : κ → ℂ) (w : Fin N → ι)
    (w' : κ → Fin N → ι)
    (hw : ∀ η a, w' η (Fin.cast h (Fin.castAdd n a)) = w (Fin.cast h (Fin.castAdd n a)))
    (hS : unitWord v n (fun a ↦ w (Fin.cast h (Fin.natAdd l a))) ≫ S =
      ∑ η, t η • unitWord v n fun a ↦ w' η (Fin.cast h (Fin.natAdd l a))) :
    markWord c v N (Fin.cast h (Fin.castAdd n j)) w ≫ tailOp h S =
      ∑ η, t η • markWord c v N (Fin.cast h (Fin.castAdd n j)) (w' η) := by
  simp only [markWord_cut_mark c v h, hw, Category.assoc, Iso.hom_inv_id_assoc,
    tensorHom_comp_whiskerLeft_assoc, hS, tensor_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

end Unit

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C) (X X' : C) [ExactPairing X X']

section Arc

/-- An operator on an arc of unit letters behind the mark in the cell `0`. -/
private theorem arcOp_comp_markWord_unitArc {b : C} (c : b ⟶ X) {k n N : ℕ} [NeZero N]
    (h : k + n = N) (T : tensorPow X k ⟶ tensorPow X k) {ι : Type*} [Fintype ι] (t : ι → ℂ) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i + k ≤ N) (w : Fin N → (𝟙_ C ⟶ X)) (w' : ι → Fin N → (𝟙_ C ⟶ X))
    (hw : ∀ η, ∀ r : Fin N, (r : ℕ) < i ∨ i + k ≤ r → w' η r = w r)
    (hT : unitWord id k (fun a ↦ w ⟨i + a, by omega⟩) ≫ T =
      ∑ η, t η • unitWord id k fun a ↦ w' η ⟨i + a, by omega⟩) (f : z.1 ⟶ b) :
    arcOp z X X' h (i : ℤ) T (f ≫ markWord c id N 0 w) =
      ∑ η, t η • (f ≫ markWord c id N 0 (w' η)) := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hi'
  have h' : i + (k + p) = N := by omega
  have e : (0 : Fin N) = Fin.cast h' (Fin.castAdd (k + p) ⟨0, hi⟩) := Fin.ext (by simp)
  rw [arcOp_natCast z X X' h h', Linear.rightComp_apply, Category.assoc, e,
    markWord_comp_tailOp c id h' ⟨0, hi⟩ t w w' (fun η a ↦ hw η _ (.inl (by simp))),
    Preadditive.comp_sum]
  · simp only [Linear.comp_smul]
  · refine unitWord_comp_headOp id rfl t _ _ (fun η a ↦ hw η _ (.inr ?_)) hT
    simp [← Nat.add_assoc]

/-- One step of the moving letter, which may change on the way.
`module: sector-clock-chart.chart` -/
theorem arcOp_comp_pairWord_step {A c : C} {ι : Type*} (v : ι → (𝟙_ C ⟶ X)) {M : ℕ} (β : A ⟶ X)
    (γ γ' : c ⟶ X) (T : tensorPow X 2 ⟶ tensorPow X 2) (r l : ι)
    (hT : (ρ_ c).inv ≫ letterPair γ (v r) ≫ T = (λ_ c).inv ≫ letterPair (v l) γ')
    (h : 2 + M = M + 2) (u : z.1 ⟶ A ⊗ c) (y : Fin M) (w : Fin (M + 1) → ι) (hw : w y.succ = r) :
    arcOp z X X' h (y + 1 : ℕ) T (u ≫ pairWord β γ v (M + 1) y.castSucc w) =
      u ≫ pairWord β γ' v (M + 1) y.succ (Function.update w y.castSucc l) := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt y.isLt
  have h' : (y : ℕ) + (2 + p) = M + 1 := by omega
  rw [arcOp_natCast z X X' h (p := p) (by omega), Linear.rightComp_apply]
  refine (congrArg ((u ≫ pairWord β γ v (M + 1) y.castSucc w) ≫ ·)
    (tailOp_succ (X := X) (by omega) h' (headOp rfl T))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (u ≫ ·) ?_)
  rw [pairWord, pairWord, ← markWord_castSucc_comp_tailOp v γ γ' hT y h' w hw]
  exact tensorHom_comp_whiskerLeft _ _ _

/-- An operator on two neighbouring unit letters behind the mark in the cell `0`.
`module: sector-clock-chart.chart` -/
theorem arcOp_comp_markWord_unitPair {b : C} (c : b ⟶ X) {n N : ℕ} [NeZero N] (h : 2 + n = N)
    (T : tensorPow X 2 ⟶ tensorPow X 2) (i : ℕ) (hi : 1 ≤ i) (hi' : i + 1 < N)
    (w w' : Fin N → (𝟙_ C ⟶ X)) (hw : ∀ r : Fin N, (r : ℕ) ≠ i → (r : ℕ) ≠ i + 1 → w' r = w r)
    (hT : letterPair (w ⟨i, by omega⟩) (w ⟨i + 1, hi'⟩) ≫ T =
      letterPair (w' ⟨i, by omega⟩) (w' ⟨i + 1, hi'⟩)) (f : z.1 ⟶ b) :
    arcOp z X X' h (i : ℤ) T (f ≫ markWord c id N 0 w) = f ≫ markWord c id N 0 w' := by
  refine (arcOp_comp_markWord_unitArc z X X' c h T (fun _ : Unit ↦ 1) i hi (by omega) w (fun _ ↦ w')
    (fun _ r hr ↦ hw r (by omega) (by omega)) ?_ f).trans (by simp)
  simp only [unitWord_two, Finset.univ_unique, Finset.sum_singleton, one_smul, Category.assoc]
  exact congrArg _ hT

/-- An operator on one unit letter behind the mark in the cell `0`.
`module: sector-clock-chart.chart` -/
theorem arcOp_comp_markWord_unitCell {b : C} (c : b ⟶ X) {n N : ℕ} [NeZero N] (h : 1 + n = N)
    (T : tensorPow X 1 ⟶ tensorPow X 1) {ι : Type*} [Fintype ι] (t : ι → ℂ) (i : ℕ) (hi : 1 ≤ i)
    (hi' : i < N) (w : Fin N → (𝟙_ C ⟶ X)) (w' : ι → Fin N → (𝟙_ C ⟶ X))
    (hw : ∀ η, ∀ r : Fin N, (r : ℕ) ≠ i → w' η r = w r)
    (hT : w ⟨i, hi'⟩ ≫ (ρ_ X).inv ≫ T = ∑ η, t η • (w' η ⟨i, hi'⟩ ≫ (ρ_ X).inv)) (f : z.1 ⟶ b) :
    arcOp z X X' h (i : ℤ) T (f ≫ markWord c id N 0 w) =
      ∑ η, t η • (f ≫ markWord c id N 0 (w' η)) := by
  refine arcOp_comp_markWord_unitArc z X X' c h T t i hi (by omega) w w'
    (fun η r hr ↦ hw η r (by omega)) ?_ f
  simp only [unitWord_one]
  exact (Category.assoc _ _ _).trans hT

variable [IsStandard X X']

/-- An operator on one cell that vanishes on the letter there vanishes on the word.
`module: sector-clock-chart.chart` -/
theorem arcOp_comp_objectWord_eq_zero (hz : z.2.IsUnitary) {n N : ℕ} (h : 1 + n = N)
    (T : tensorPow X 1 ⟶ tensorPow X 1) (t : Fin N) {A : Fin N → C} (v : ∀ i, A i ⟶ X)
    (hT : v t ≫ (ρ_ X).inv ≫ T = 0) (f : z.1 ⟶ wordObj N A) :
    arcOp z X X' h (t : ℕ) T (f ≫ objectWord N v) = 0 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨Ψ, -, hΨ⟩ := exists_objectWord_window z hz h ((t : ℕ) : ℤ) A
  have ht : (finRotate N ^ ((t : ℕ) : ℤ)) (Fin.cast h (Fin.castAdd n 0)) = t := by
    apply Fin.ext
    rw [zpow_natCast, val_finRotate_pow]
    simp [Nat.mod_eq_of_lt t.isLt]
  have hT' : v ((finRotate N ^ ((t : ℕ) : ℤ)) (Fin.cast h (Fin.castAdd n 0))) ≫
      (ρ_ X).inv ≫ T = 0 := by
    rw [ht]
    exact hT
  rw [hΨ X X' v f]
  refine (arcOp_comp_objectWord z X X' (ι := Empty) h _ (A' := fun s ↦ s.elim) (fun s ↦ s.elim) _ T
    (fun s ↦ s.elim) ?_ _ _).trans (by simp)
  have e {B : C} (x : B ⟶ X) (hx : x ≫ (ρ_ X).inv ≫ T = 0) : (x ⊗ₘ 𝟙 (𝟙_ C)) ≫ T = 0 := by
    have h : (x ⊗ₘ 𝟙 (𝟙_ C)) = (ρ_ B).hom ≫ x ≫ (ρ_ X).inv := by simp
    refine (congrArg (· ≫ T) h).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg _ ((Category.assoc _ _ _).trans hx)).trans Limits.comp_zero
  exact (e _ hT').trans (Finset.sum_of_isEmpty _).symm

/-- The states of a word on the ring are the turned states of the word whose letters are turned
back. `module: sector-clock-chart.chart` -/
theorem exists_eq_comp_objectWord_iff_turn (hz : z.2.IsUnitary) {N : ℕ} (j : ℕ) {A : Fin N → C}
    (v : ∀ i, A i ⟶ X) (ψ : z.1 ⟶ tensorPow X N) :
    (∃ f : z.1 ⟶ wordObj N A, ψ = f ≫ objectWord N v) ↔
      ∃ f : z.1 ⟶ wordObj N fun i ↦ A ((finRotate N ^ j) i),
        ψ = (ringRotation z X X' N ^ j) (f ≫ objectWord N fun i ↦ v ((finRotate N ^ j) i)) := by
  obtain rfl | hN := N.eq_zero_or_pos
  · have e : ringRotation z X X' 0 ^ j = 1 := one_pow j
    simp only [e]
    rfl
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨Ψ, -, hΨ⟩ := exists_objectWord_window z hz (Nat.zero_add N) (j : ℤ) A
  have key (r : Fin N → Fin N) (hr : r = fun i ↦ (finRotate N ^ (j : ℤ))
      (Fin.cast (Nat.zero_add N) (Fin.natAdd 0 i))) :
      ∃ Φ : (z.1 ⟶ wordObj N A) ≃ₗ[ℂ] (z.1 ⟶ wordObj N fun i ↦ A (r i)), ∀ f,
        f ≫ objectWord N v = (ringRotation z X X' N ^ j) (Φ f ≫ objectWord N fun i ↦ v (r i)) := by
    subst hr
    let σ := finRotate N ^ (j : ℤ)
    let L : wordObj 0 (fun i ↦ A (σ (Fin.cast (Nat.zero_add N) (Fin.castAdd N i)))) ⊗
        wordObj N (fun i ↦ A (σ (Fin.cast (Nat.zero_add N) (Fin.natAdd 0 i)))) ≅
      wordObj N fun i ↦ A (σ (Fin.cast (Nat.zero_add N) (Fin.natAdd 0 i))) := λ_ _
    have nat {B Y : C} (W : B ⟶ Y) :
        (𝟙 (𝟙_ C) ⊗ₘ W) ≫ (λ_ Y).hom = (λ_ B).hom ≫ W := by simp
    refine ⟨Ψ ≪≫ₗ Linear.homCongr ℂ (Iso.refl z.1) L, fun f ↦ ?_⟩
    have hL : (Ψ ≪≫ₗ Linear.homCongr ℂ (Iso.refl z.1) L) f = Ψ f ≫ L.hom := by
      simp [Linear.homCongr_apply]
    rw [hΨ X X' v f, hL, zpow_natCast, tensorPowIso_zero, Category.assoc]
    exact congrArg (fun m ↦ (ringRotation z X X' N ^ j) (Ψ f ≫ m)) (nat _)
  obtain ⟨Φ, hΦ⟩ := key ⇑(finRotate N ^ j) <| funext fun i ↦ by
    rw [zpow_natCast]
    exact congrArg _ (Fin.ext (by simp))
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨Φ f, hΦ f⟩
  · rintro ⟨f, rfl⟩
    exact ⟨Φ.symm f, by rw [hΦ, Φ.apply_symm_apply]⟩

/-- An operator on the arc from the cell `i` on, applied to a state turned by `j` cells, is the
operator on the arc from the cell `i - j` on, turned by `j` cells. The number `i - j` is taken
modulo the length of the ring. `module: sector-clock-chart.chart` -/
theorem arcOp_ringRotation_pow (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] {k n N : ℕ} (h : k + n = N) (T : tensorPow X k ⟶ tensorPow X k)
    (i j : Fin N) (ψ : z.1 ⟶ tensorPow X N) :
    arcOp z X X' h ((i : ℕ) : ℤ) T ((ringRotation z X X' N ^ (j : ℕ)) ψ) =
      (ringRotation z X X' N ^ (j : ℕ)) (arcOp z X X' h (((i - j : Fin N) : ℕ) : ℤ) T ψ) := by
  have : NeZero N := ⟨by have := i.isLt; omega⟩
  have e : arcOp z X X' h ((i : ℕ) : ℤ) T =
      arcOp z X X' h ((((i - j : Fin N) : ℕ) : ℤ) + ((j : ℕ) : ℤ)) T := by
    refine arcOp_eq_of_intCast_eq z hz a' X X' h ?_ T
    have h₂ : (((i - j : Fin N) : ℕ) + (j : ℕ)) % N = i := by
      rw [← Fin.val_add, sub_add_cancel]
    rw [← h₂]
    push_cast [ZMod.natCast_mod]
    rfl
  rw [e, arcOp_add_start, zpow_natCast, zpow_neg, zpow_natCast]
  exact congrArg (fun φ ↦ (ringRotation z X X' N ^ (j : ℕ)) (arcOp z X X' h _ T φ))
    ((ringRotation z X X' N ^ (j : ℕ)).symm_apply_apply ψ)

end Arc

end Center

end CategoryTheory

namespace CftAnyons

open UnitChart

section Code

variable {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- A unitary of the data space that is the word shift on the sparse code. Its powers preserve every
subspace that contains the code, and bring a code word that is read from the cell `k` on back to its
order on the ring. `module: sector-clock-chart.chart` -/
theorem exists_dataRotation [Nonempty V] (hn : 2 ≤ n) (hR : 2 ≤ R) :
    ∃ Sh : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (n * R) → Option V),
      (∀ (k : ℕ), ∀ x ∈ sparsePrefixSpace n R V (n * R),
        (Sh ^ k) x = (wordShift (n * R) (Option V) ^ k) x) ∧
      (∀ (k : ℕ) (d : Fin (n * R) → Option V),
        EuclideanSpace.single d (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) →
        EuclideanSpace.single (fun i ↦ d ((finRotate (n * R) ^ k) i)) (1 : ℂ) ∈
            sparsePrefixSpace n R V (n * R) ∧
          (Sh ^ k) (EuclideanSpace.single (fun i ↦ d ((finRotate (n * R) ^ k) i)) (1 : ℂ)) =
            EuclideanSpace.single d 1) ∧
      ∀ Y : Submodule ℂ (EuclideanSpace ℂ (Fin (n * R) → Option V)),
        sparsePrefixSpace n R V (n * R) ≤ Y → ∀ (k : ℕ) x, (Sh ^ k) x ∈ Y ↔ x ∈ Y := by
  have : NeZero (n * R) := ⟨by positivity⟩
  obtain ⟨Sh, hpow, -, -, hmem⟩ := exists_codeRotation (R := R) (V := V) (by omega : 1 ≤ n)
  refine ⟨Sh, fun k x hx ↦ hpow k ⟨x, hx⟩, fun k d hd ↦ ?_, fun Y hY k x ↦ hmem Y hY k x⟩
  obtain ⟨x, hx⟩ := (Sh ^ k).surjective (EuclideanSpace.single d 1)
  have hxX : x ∈ sparsePrefixSpace n R V (n * R) := (hmem _ le_rfl k x).1 (hx ▸ hd)
  have e : x = EuclideanSpace.single (fun i ↦ d ((finRotate (n * R) ^ k) i)) 1 := by
    apply (wordShift (n * R) (Option V) ^ k).injective
    rw [← hpow k ⟨x, hxX⟩, hx, wordShift_pow_single]
    congr 1
    funext i
    refine congrArg d (Fin.ext ?_)
    rw [val_finRotate_pow]
    conv_lhs => rw [← sub_add_cancel i (Fin.ofNat (n * R) k), Fin.val_add]
    simp
  exact e ▸ ⟨hxX, hx⟩

end Code

namespace MoveEdge

variable {Q : Type*} {n R : ℕ} (hN : 3 ≤ n * R) (δ : ℝ) (e : MoveEdge Q (n * R)) (q : Q)
  (j : Fin (n * R))

/-- The letters of the source and of the target word at the edge are those of the kind. -/
private theorem kind_letters : e.src e.1.2.1 = e.kind.src.1 ∧
    e.src (finRotate (n * R) e.1.2.1) = e.kind.src.2 ∧ e.tgt e.1.2.1 = e.kind.tgt.1 ∧
      e.tgt (finRotate (n * R) e.1.2.1) = e.kind.tgt.2 := by
  have h := e.tgt_pair
  rw [← e.kind_tgt] at h
  exact ⟨congrArg Prod.fst e.kind_src.symm, congrArg Prod.snd e.kind_src.symm, congrArg Prod.fst h,
    congrArg Prod.snd h⟩

/-- The weight of an edge is that of its kind. -/
private theorem weight_eq : e.weight δ = e.kind.weight δ := by
  have h : e.1.1 e.1.2.1 = e.kind.src.1 := e.kind_letters.1
  rw [weight, h]
  cases e.kind <;> rfl

include hN

/-- The edge from the idle word to the first sweep word. `module: sector-clock-chart.chart` -/
theorem kind_of_idle_sweep {y : Fin (n * R - 1)} (hy : y.val = 0)
    (hs : e.src = clockPathWord q j .idle) (ht : e.tgt = clockPathWord q j (.sweep y)) :
    e.kind = .emit q ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = 0 ∧ e.weight δ = δ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := e.kind_letters
  rw [weight_eq]
  rw [hs] at h₁ h₂
  rw [ht] at h₃ h₄
  generalize e.kind = μ at *
  cases μ <;> simp only [clockPathWord, ClockMove.src, ClockMove.tgt] at h₁ h₂ h₃ h₄ <;>
    split_ifs at h₁ h₃
  simp_all [ClockMove.weight]

/-- An edge between two sweep words. `module: sector-clock-chart.chart` -/
theorem kind_of_sweep_sweep {y y' : Fin (n * R - 1)} (hy : y'.val = y.val + 1)
    (hs : e.src = clockPathWord q j (.sweep y)) (ht : e.tgt = clockPathWord q j (.sweep y')) :
    e.kind = .carry q ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = y.val + 1 ∧ e.weight δ = 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := e.kind_letters
  rw [weight_eq]
  rw [hs] at h₁ h₂
  rw [ht] at h₃ h₄
  generalize e.kind = μ at *
  cases μ <;> simp only [clockPathWord, ClockMove.src, ClockMove.tgt] at h₁ h₂ h₃ h₄ <;>
    split_ifs at h₁ h₃
  all_goals simp_all [ClockMove.weight]

/-- The edge from the finished word to the last sweep word. `module: sector-clock-chart.chart` -/
theorem kind_of_done_sweep {y : Fin (n * R - 1)} (hy : y.val + 2 = n * R)
    (hs : e.src = clockPathWord q j .done) (ht : e.tgt = clockPathWord q j (.sweep y)) :
    e.kind = .absorb q ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = n * R - 1 ∧ e.weight δ = 1 := by
  sorry

/-- The edge from the idle word to the first branch word. `module: sector-clock-chart.chart` -/
theorem kind_of_idle_branch {k : Fin (n * R - 1)} (hk : k.val = 0)
    (hs : e.src = clockPathWord q j .idle) (ht : e.tgt = clockPathWord q j (.branch k)) :
    e.kind = .collect q (by omega) ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = 0 ∧ e.weight δ = δ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := e.kind_letters
  rw [weight_eq]
  rw [hs] at h₁ h₂
  rw [ht] at h₃ h₄
  generalize e.kind = μ at *
  cases μ <;> simp only [clockPathWord, ClockMove.src, ClockMove.tgt] at h₁ h₂ h₃ h₄ <;>
    split_ifs at h₁ h₃
  simp_all [ClockMove.weight]

/-- An edge between two branch words. `module: sector-clock-chart.chart` -/
theorem kind_of_branch_branch {k k' : Fin (n * R - 1)} (hk : k'.val = k.val + 1)
    (hs : e.src = clockPathWord q j (.branch k)) (ht : e.tgt = clockPathWord q j (.branch k')) :
    e.kind = .extend q (k.val + 1) (by omega) (by omega) ∧
      ((e.1.2.1 - j : Fin (n * R)) : ℕ) = k.val + 1 ∧ e.weight δ = 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := e.kind_letters
  rw [weight_eq]
  rw [hs] at h₁ h₂
  rw [ht] at h₃ h₄
  generalize e.kind = μ at *
  cases μ <;> simp only [clockPathWord, ClockMove.src, ClockMove.tgt] at h₁ h₂ h₃ h₄ <;>
    split_ifs at h₁ h₃
  simp_all [ClockMove.weight]

end MoveEdge

end CftAnyons
