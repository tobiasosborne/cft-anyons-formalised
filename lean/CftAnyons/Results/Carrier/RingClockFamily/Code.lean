/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingClock
public import CftAnyons.ForMathlib.FinRotatePow
public import CftAnyons.Results.Carrier.ClockWordMatrix
public import CftAnyons.Results.Carrier.RingClockForm
public import CftAnyons.Results.Carrier.UnitCodeRing

/-!
# The clock Hamiltonian of the ring on words

On a state `f ≫ b_u` with `f : z ⟶ 𝟙` and a word `u` of decorated letters the clock Hamiltonian of
the ring acts by the matrix of the clock Hamiltonian on words. The matrix is the same for every
puncture `z`, since an arc operator only replaces the letters on its arc.
-/

@[expose] public section

universe v u

open CftAnyons CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-! ### The local terms on words -/

section Terms

variable {B : C} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  {b : Letter n R V → (𝟙_ C ⟶ B)}
  (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))

/-- The scalar `2 (1 - Z⁻¹) - N⁻²` of the clock Hamiltonian. -/
private noncomputable def shift (N : ℕ) : ℝ := 2 * (1 - (clockNorm N)⁻¹) - ((N : ℝ) ^ 2)⁻¹

/-- The matrix of the term on one block. -/
private noncomputable def siteMatrix (j : Fin (n * R)) :
    Matrix (Fin 1 → Letter n R V) (Fin 1 → Letter n R V) ℂ :=
  open Classical in fun p q ↦
    ((((n * R : ℕ) : ℝ) ^ 2) ^ 20 : ℝ) *
        (markSite p q - ((shift (n * R) / (n * R : ℕ) : ℝ) : ℂ) * if p = q then 1 else 0) +
      programSite K j p q

/-- The matrix of the term on two blocks. -/
private noncomputable def bondMatrix (n R : ℕ) (V : Type*) [Fintype V] :
    Matrix (Fin 2 → Letter n R V) (Fin 2 → Letter n R V) ℂ := fun p q ↦
  ((((n * R : ℕ) : ℝ) ^ 2) ^ 54 : ℝ) * selectorPair (((n * R : ℕ) : ℝ) ^ 2)⁻¹ p q +
    ((((n * R : ℕ) : ℝ) ^ 2) ^ 20 : ℝ) * hoppingPair p q

private theorem unitWord_comp_clockSiteTerm (hb : IsUnitCopies b) (j : Fin (n * R))
    (u : Fin 1 → Letter n R V) :
    unitWord b 1 u ≫ clockSiteTerm b K j = ∑ w, siteMatrix K j u w • unitWord b 1 w := by
  classical
  have h₁ : clockSiteTerm b K j =
      (((((n * R : ℕ) : ℝ) ^ 2) ^ 54 : ℝ) : ℂ) • (𝟙 (tensorPow B 1) - wordGate b 1 1) +
        (((((n * R : ℕ) : ℝ) ^ 2) ^ 20 : ℝ) : ℂ) • (wordGate b 1 markSite -
          ((shift (n * R) / (n * R : ℕ) : ℝ) : ℂ) • 𝟙 _) + wordGate b 1 (programSite K j) := by
    rw [wordGate_one]
    rfl
  have h₂ (c : ℂ) : c • unitWord b 1 u = ∑ w, (c * if u = w then 1 else 0) • unitWord b 1 w := by
    simp
  have h₃ : unitWord b 1 u = ∑ w, (1 : Matrix _ _ ℂ) u w • unitWord b 1 w := by
    simp [Matrix.one_apply]
  rw [h₁]
  simp only [Preadditive.comp_add, Linear.comp_smul, Preadditive.comp_sub,
    unitWord_comp_wordGate hb, Category.comp_id, ← h₃, sub_self, smul_zero, zero_add]
  rw [h₂, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← sub_smul, smul_smul, ← add_smul]
  rfl

omit [DecidableEq V] in
private theorem unitWord_comp_clockBondTerm (hb : IsUnitCopies b) (u : Fin 2 → Letter n R V) :
    unitWord b 2 u ≫ clockBondTerm b = ∑ w, bondMatrix n R V u w • unitWord b 2 w := by
  simp only [clockBondTerm, Preadditive.comp_add, Linear.comp_smul, unitWord_comp_wordGate hb,
    bondMatrix, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

end Terms

/-! ### The matrix on words -/

section Matrix

variable {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))

omit [DecidableEq V] in
open Classical in
/-- The basis vectors of the decorated words are orthonormal. -/
private theorem inner_word (u w : Fin (n * R) → Letter n R V) :
    ⟪(PiLp.single 2 (fun i ↦ (w i).1) (EuclideanSpace.single (fun i ↦ (w i).2) 1) : Words n R V),
      (PiLp.single 2 (fun i ↦ (u i).1) (EuclideanSpace.single (fun i ↦ (u i).2) 1) :
        Words n R V)⟫_ℂ = if u = w then 1 else 0 := by
  let g (s : Σ v : Fin (n * R) → ClockLetter Unit (n * R), ∀ i, Payload n R V (v i)) :
    Fin (n * R) → Letter n R V := fun i ↦ ⟨s.1 i, s.2 i⟩
  have hg : Function.Injective g := Function.LeftInverse.injective
    (g := fun u ↦ ⟨fun i ↦ (u i).1, fun i ↦ (u i).2⟩) fun _ ↦ rfl
  obtain ⟨⟨v, x⟩, rfl⟩ : ∃ s, g s = u := ⟨⟨fun i ↦ (u i).1, fun i ↦ (u i).2⟩, rfl⟩
  obtain ⟨⟨v', y⟩, rfl⟩ : ∃ s, g s = w := ⟨⟨fun i ↦ (w i).1, fun i ↦ (w i).2⟩, rfl⟩
  simp only [hg.eq_iff]
  change ⟪(PiLp.single 2 v' (EuclideanSpace.single y (1 : ℂ)) : Words n R V),
    (PiLp.single 2 v (EuclideanSpace.single x (1 : ℂ)) : Words n R V)⟫_ℂ = _
  rw [PiLp.inner_single_left]
  by_cases hv : v = v'
  · subst hv
    rw [PiLp.single_eq_same, EuclideanSpace.inner_single_left]
    simp [eq_comm]
  · rw [PiLp.single_eq_of_ne _ (Ne.symm hv)]
    simp [hv]

open Classical in
/-- The matrix of the clock Hamiltonian on words as a sum over sites and bonds. -/
private theorem inner_wordHamiltonian (h : 2 ≤ n * R) (u w : Fin (n * R) → Letter n R V) :
    ⟪(PiLp.single 2 (fun i ↦ (w i).1) (EuclideanSpace.single (fun i ↦ (w i).2) 1) : Words n R V),
      wordHamiltonian K
        (PiLp.single 2 (fun i ↦ (u i).1) (EuclideanSpace.single (fun i ↦ (u i).2) 1))⟫_ℂ =
      ∑ j, ((if ∀ i, i ≠ j → u i = w i then siteMatrix K j ![u j] ![w j] else 0) +
        if ∀ i, i ≠ j → i ≠ finRotate (n * R) j → u i = w i then
          bondMatrix n R V ![u j, u (finRotate (n * R) j)] ![w j, w (finRotate (n * R) j)]
        else 0) := by
  let e (w : Fin (n * R) → Letter n R V) : Words n R V :=
    PiLp.single 2 (fun i ↦ (w i).1) (EuclideanSpace.single (fun i ↦ (w i).2) 1)
  have he : ⟪e w, e u⟫_ℂ = if u = w then 1 else 0 := by
    exact inner_word u w
  have hN : ((n * R : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n * R ≠ 0)
  let s : ℝ := ((n * R : ℕ) : ℝ) ^ 2
  have h₁ : ⟪e w, wordHamiltonian K (e u)⟫_ℂ = ((s ^ 54 : ℝ) : ℂ) *
      ⟪e w, clockSelector s⁻¹ (F := Fibre n R V) (M := fun e ↦ Fibre n R V e.src)
        (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ pairMap e.1.2.1) (e u)⟫_ℂ +
      ((s ^ 20 : ℝ) : ℂ) * (⟪e w, markHopping (F := Fibre n R V) (fun _ ↦ 1)
        (fun e ↦ pairMap e.1.2.1) (e u)⟫_ℂ -
          ((2 * (1 - (clockNorm (n * R))⁻¹) : ℝ) : ℂ) * ⟪e w, e u⟫_ℂ) +
      ⟪e w, blockDiag (program s⁻¹ K) (e u)⟫_ℂ := by
    simp only [← inner_smul_right, ← inner_sub_right, ← inner_add_right, Complex.coe_smul]
    rfl
  have hd : ∑ j : Fin (n * R), (if ∀ i, i ≠ j → u i = w i then
      ((shift (n * R) / (n * R : ℕ) : ℝ) : ℂ) * (if ![u j] = ![w j] then 1 else 0) else 0) =
        (shift (n * R) : ℂ) * if u = w then 1 else 0 := by
    have hj (j : Fin (n * R)) : (if ∀ i, i ≠ j → u i = w i then
        ((shift (n * R) / (n * R : ℕ) : ℝ) : ℂ) * (if ![u j] = ![w j] then 1 else 0) else 0) =
          ((shift (n * R) / (n * R : ℕ) : ℝ) : ℂ) * if u = w then 1 else 0 := by
      by_cases hu : u = w
      · simp [hu]
      · by_cases ho : ∀ i, i ≠ j → u i = w i
        · have : ![u j] ≠ ![w j] := fun h' ↦ hu (funext fun i ↦ by
            by_cases hi : i = j
            · exact hi ▸ congrFun h' 0
            · exact ho i hi)
          simp [hu, this]
        · simp [hu, ho]
    rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, Complex.ofReal_div, Complex.ofReal_natCast, mul_div_cancel₀ _ hN]
  refine h₁.trans ?_
  rw [inner_clockSelector h, inner_markHopping h, inner_program, he]
  have hs : ((2 * (1 - (clockNorm (n * R))⁻¹) : ℝ) : ℂ) =
      (shift (n * R) : ℂ) + ((((n * R : ℕ) : ℝ) ^ 2)⁻¹ : ℂ) := by
    rw [shift]
    push_cast
    ring
  have hsite (j : Fin (n * R)) : (if ∀ i, i ≠ j → u i = w i then
      siteMatrix K j ![u j] ![w j] else 0) =
        ((s ^ 20 : ℝ) : ℂ) * (if ∀ i, i ≠ j → u i = w i then markSite ![u j] ![w j] else 0) -
        ((s ^ 20 : ℝ) : ℂ) * (if ∀ i, i ≠ j → u i = w i then
          ((shift (n * R) / (n * R : ℕ) : ℝ) : ℂ) * (if ![u j] = ![w j] then 1 else 0) else 0) +
        if ∀ i, i ≠ j → u i = w i then programSite K j ![u j] ![w j] else 0 := by
    split_ifs <;> simp [siteMatrix, s, *]
    ring
  have hbond (j : Fin (n * R)) : (if ∀ i, i ≠ j → i ≠ finRotate (n * R) j → u i = w i then
      bondMatrix n R V ![u j, u (finRotate (n * R) j)] ![w j, w (finRotate (n * R) j)] else 0) =
        ((s ^ 54 : ℝ) : ℂ) * (if ∀ i, i ≠ j → i ≠ finRotate (n * R) j → u i = w i then
          selectorPair s⁻¹ ![u j, u (finRotate (n * R) j)] ![w j, w (finRotate (n * R) j)] else 0) +
        ((s ^ 20 : ℝ) : ℂ) * (if ∀ i, i ≠ j → i ≠ finRotate (n * R) j → u i = w i then
          hoppingPair ![u j, u (finRotate (n * R) j)] ![w j, w (finRotate (n * R) j)] else 0) := by
    split_ifs
    · rfl
    · simp
  simp only [hsite, hbond, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hd, hs]
  split_ifs <;> ring

omit [DecidableEq V] in
open Classical in
/-- The basis vectors of the decorated words form an orthonormal basis.
Auxiliary to `module: ring-clock-family.lower`. -/
theorem exists_orthonormalBasis_words (n R : ℕ) (V : Type*) [Fintype V] :
    ∃ E : OrthonormalBasis (Fin (n * R) → Letter n R V) ℂ (Words n R V), ∀ w, E w =
      PiLp.single 2 (fun i ↦ (w i).1) (EuclideanSpace.single (fun i ↦ (w i).2) 1) := by
  let e (w : Fin (n * R) → Letter n R V) : Words n R V :=
    PiLp.single 2 (fun i ↦ (w i).1) (EuclideanSpace.single (fun i ↦ (w i).2) 1)
  have he : Orthonormal ℂ e := orthonormal_iff_ite.2 fun w u ↦
    (inner_word u w).trans (by simp [eq_comm])
  have hs : (Submodule.span ℂ (Set.range e))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    ext v y
    have h := (Submodule.mem_orthogonal _ _).1 hx _
      (Submodule.subset_span ⟨fun i ↦ ⟨v i, y i⟩, rfl⟩)
    change ⟪(PiLp.single 2 v (EuclideanSpace.single y (1 : ℂ)) : Words n R V), x⟫_ℂ = 0 at h
    rw [PiLp.inner_single_left, EuclideanSpace.inner_single_left, map_one, one_mul] at h
    exact h
  exact ⟨OrthonormalBasis.mkOfOrthogonalEqBot he hs, fun w ↦
    congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk he hs) w⟩

end Matrix

open Classical in
/-- On a word of letters the clock Hamiltonian of the ring acts by the matrix of the clock
Hamiltonian on words, at every puncture. `module: ring-clock-family.code` -/
theorem clockHamiltonian_comp_unitWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C)
    (hz : z.2.IsUnitary) (a' B B' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing B B'] [IsStandard B B'] {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {b : Letter n R V → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (f : z.1 ⟶ 𝟙_ C) (u : Fin (n * R) → Letter n R V) :
    let e (w : Fin (n * R) → Letter n R V) : Words n R V :=
      PiLp.single 2 (fun i ↦ (w i).1) (EuclideanSpace.single (fun i ↦ (w i).2) 1)
    clockHamiltonian z a' B B' b h K (f ≫ unitWord b (n * R) u) =
      ∑ w, ⟪e w, wordHamiltonian K (e u)⟫_ℂ • (f ≫ unitWord b (n * R) w) := by
  intro e
  have h₁ : clockHamiltonian z a' B B' b h K (f ≫ unitWord b (n * R) u) =
      ∑ j : Fin (n * R), (arcOp z B B' (show 1 + (n * R - 1) = n * R by omega) (j : ℤ)
          (clockSiteTerm b K j) (f ≫ unitWord b (n * R) u) +
        arcOp z B B' (show 2 + (n * R - 2) = n * R by omega) (j : ℤ) (clockBondTerm b)
          (f ≫ unitWord b (n * R) u)) := by
    exact sum_apply _ _ (_ : RingSpace z a' B (n * R))
  rw [h₁]
  simp only [arcOp_comp_unitWord_eq_sum z hz B B' b _ _ _ (unitWord_comp_clockSiteTerm K hb _),
    arcOp_comp_unitWord_eq_sum z hz B B' b _ _ _ (unitWord_comp_clockBondTerm hb), finWindow_one, finWindow_two,
    ← Finset.sum_add_distrib, ← add_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • _) (Eq.trans ?_ (inner_wordHamiltonian K h u w).symm)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h₁ (u : Fin (n * R) → Letter n R V) : u ∘ ![j] = ![u j] := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  have h₂ (u : Fin (n * R) → Letter n R V) :
      u ∘ ![j, finRotate (n * R) j] = ![u j, u (finRotate (n * R) j)] := by
    funext i
    fin_cases i <;> rfl
  have r₁ (i : Fin (n * R)) : i ∉ Set.range ![j] ↔ i ≠ j := by simp
  have r₂ (i : Fin (n * R)) :
      i ∉ Set.range ![j, finRotate (n * R) j] ↔ i ≠ j ∧ i ≠ finRotate (n * R) j := by
    simp [-finRotate_apply, and_comm]
  simp only [h₁, h₂, r₁, r₂, and_imp]

end CategoryTheory.Center
