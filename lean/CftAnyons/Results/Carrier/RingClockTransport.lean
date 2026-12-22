/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.UnitaryFusion.UnitBlock
public import CftAnyons.Defs.UnitaryFusion.UnitTrace
public import CftAnyons.ForMathlib.FinRotate
public import CftAnyons.Results.Carrier.ClockWordMatrix
public import CftAnyons.Results.Carrier.NeutralChartBridge

/-!
# The clock Hamiltonian of the neutral ring on the letter code

Words of decorated letters are states of the ring round the unit of the centre. This map is an
isometry onto the states without unused blocks, and it turns the clock Hamiltonian on words into
the sum of arc operators that defines the clock Hamiltonian of the ring.
-/

@[expose] public section

universe v u

open CftAnyons CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap

/-! ### Windows -/

section Window

private theorem val_finRotate_pow {N : ℕ} (a : ℕ) (j : Fin N) :
    ((finRotate N ^ a : Equiv.Perm (Fin N)) j : ℕ) = (j.val + a) % N := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod]
    rfl

variable {N k r : ℕ} (hk : k + r = N) (j : Fin N)

/-- The site number `a` of the window of length `k` that starts at `j`. -/
private def window (a : Fin k) : Fin N :=
  (finRotate N ^ (j : ℤ)) (Fin.cast hk (Fin.castAdd r a))

private theorem window_zero (hk : k + r = N) (h : 0 < k) : window hk j ⟨0, h⟩ = j := by
  apply Fin.ext
  rw [window, zpow_natCast, val_finRotate_pow]
  simp [Nat.mod_eq_of_lt j.isLt]

private theorem window_one (hk : k + r = N) (h : 1 < k) : window hk j ⟨1, h⟩ = finRotate N j := by
  apply Fin.ext
  rw [window, zpow_natCast, val_finRotate_pow, val_finRotate]
  simp [add_comm]

variable {I : Type*}

/-- The word `p` on the window and the word `q` on the other sites. -/
private def fill (p : Fin k → I) (q : Fin r → I) : Fin N → I :=
  Fin.append p q ∘ Fin.cast hk.symm ∘ ⇑(finRotate N ^ (-(j : ℤ)))

private theorem fill_window (p : Fin k → I) (q : Fin r → I) (a : Fin k) :
    fill hk j p q (window hk j a) = p a := by
  simp [fill, window]

/-- A word is determined by its letters on the window and on the other sites. -/
private theorem eq_fill (u w : Fin N → I) (h : ∀ i, (∀ a, i ≠ window hk j a) → u i = w i) :
    w = fill hk j (w ∘ window hk j)
      (fun b ↦ u ((finRotate N ^ (j : ℤ)) (Fin.cast hk (Fin.natAdd k b)))) := by
  funext i
  obtain ⟨i, rfl⟩ := (finRotate N ^ (j : ℤ)).surjective i
  obtain ⟨i, rfl⟩ := (finCongr hk).surjective i
  simp only [fill, Function.comp_apply, zpow_neg, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp [window]
  · refine (h _ fun a ha ↦ ?_).symm.trans (by simp)
    have := (finRotate N ^ (j : ℤ)).injective ha
    simp [Fin.ext_iff] at this
    omega

private theorem fill_outside (u : Fin N → I) (p : Fin k → I) (i : Fin N)
    (hi : ∀ a, i ≠ window hk j a) :
    fill hk j p (fun b ↦ u ((finRotate N ^ (j : ℤ)) (Fin.cast hk (Fin.natAdd k b)))) i = u i := by
  obtain ⟨i, rfl⟩ := (finRotate N ^ (j : ℤ)).surjective i
  obtain ⟨i, rfl⟩ := (finCongr hk).surjective i
  simp only [fill, Function.comp_apply, zpow_neg, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]
  revert hi
  refine Fin.addCases (fun a hi ↦ ?_) (fun b _ ↦ ?_) i
  · exact absurd rfl (hi a)
  · simp

open Classical in
/-- A sum over the words on the window is a sum over the words that agree outside it. -/
private theorem sum_fill [Fintype I] {E : Type*} [AddCommMonoid E] (u : Fin N → I)
    (f : (Fin k → I) → (Fin N → I) → E) :
    ∑ p, f p (fill hk j p
        (fun b ↦ u ((finRotate N ^ (j : ℤ)) (Fin.cast hk (Fin.natAdd k b))))) =
      ∑ w, if ∀ i, (∀ a, i ≠ window hk j a) → u i = w i then f (w ∘ window hk j) w else 0 := by
  have hw (p : Fin k → I) (q : Fin r → I) : fill hk j p q ∘ window hk j = p :=
    funext fun a ↦ fill_window hk j p q a
  refine Fintype.sum_of_injective (fun p ↦ fill hk j p
      (fun b ↦ u ((finRotate N ^ (j : ℤ)) (Fin.cast hk (Fin.natAdd k b))))) (fun p p' h ↦ ?_) _ _
      (fun w hu ↦ ?_) fun p ↦ ?_
  · exact (hw p _).symm.trans ((congrArg (· ∘ window hk j) h).trans (hw p' _))
  · exact ite_eq_right fun h ↦ hu ⟨_, (eq_fill hk j u w h).symm⟩
  · rw [ite_eq_left fun i hi ↦ (fill_outside hk j u p i hi).symm, hw]

end Window

/-! ### The basis of decorated words -/

section Basis

variable {n R : ℕ} {V : Type*} [Fintype V]

open Classical in
/-- The basis vector of a decorated word. -/
private noncomputable abbrev vec (u : Fin (n * R) → Letter n R V) : Words n R V :=
  PiLp.single 2 (fun i ↦ (u i).1) (EuclideanSpace.single (fun i ↦ (u i).2) 1)

private theorem exists_basis : ∃ e : OrthonormalBasis (Fin (n * R) → Letter n R V) ℂ (Words n R V),
    ∀ u, e u = vec u := by
  classical
  let e : (Fin (n * R) → Letter n R V) ≃
      (Σ w : Fin (n * R) → ClockLetter Unit (n * R), ∀ i, Payload n R V (w i)) :=
    ⟨fun w ↦ ⟨fun i ↦ (w i).1, fun i ↦ (w i).2⟩, fun w i ↦ ⟨w.1 i, w.2 i⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩
  refine ⟨(Pi.orthonormalBasis fun w ↦
    EuclideanSpace.basisFun (∀ i, Payload n R V (w i)) ℂ).reindex e.symm, fun u ↦ ?_⟩
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, Pi.orthonormalBasis_apply,
    EuclideanSpace.basisFun_apply]
  rfl

private theorem words_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S T : Words n R V →L[ℂ] E} (h : ∀ u, S (vec u) = T (vec u)) : S = T := by
  obtain ⟨e, he⟩ := exists_basis (n := n) (R := R) (V := V)
  refine ContinuousLinearMap.coe_injective (e.toBasis.ext fun u ↦ ?_)
  simpa [he] using h u

/-- An operator into another space intertwines with one on words if the matrices agree. -/
private theorem comp_eq_of_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : Words n R V →L[ℂ] E) (G : E →L[ℂ] E) (L : Words n R V →L[ℂ] Words n R V)
    (h : ∀ u, G (J (vec u)) = ∑ w, ⟪vec w, L (vec u)⟫_ℂ • J (vec w)) : G ∘L J = J ∘L L := by
  obtain ⟨e, he⟩ := exists_basis (n := n) (R := R) (V := V)
  refine words_ext fun u ↦ (h u).trans ?_
  have := congrArg J (e.sum_repr (L (vec u)))
  simpa [map_sum, e.repr_apply_apply, he] using this

private theorem inner_vec [DecidableEq (Fin (n * R) → Letter n R V)]
    (u w : Fin (n * R) → Letter n R V) : ⟪vec w, vec u⟫_ℂ = if u = w then 1 else 0 := by
  obtain ⟨e, he⟩ := exists_basis (n := n) (R := R) (V := V)
  rw [← he, ← he, orthonormal_iff_ite.1 e.orthonormal]
  simp only [eq_comm]

end Basis

/-! ### Gates on the letter code -/

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

section Gates

variable (B B' : C) [ExactPairing B B'] [IsStandard B B']
  [hp : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [hs : IsStandard (𝟙_ (Center C)).1 (𝟙_ C)]
  {n R : ℕ} {V : Type*} [Fintype V] {b : Letter n R V → (𝟙_ C ⟶ B)}

local notation "Ring" => RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)

/-- The arc operator from the block `j` of the gate of a matrix. -/
private noncomputable abbrev gateAt {k r : ℕ} (hk : k + r = n * R)
    (b : Letter n R V → (𝟙_ C ⟶ B)) (t : Matrix (Fin k → Letter n R V) (Fin k → Letter n R V) ℂ)
    (j : ℤ) : Ring →L[ℂ] Ring :=
  ringOp (𝟙_ C) (arcOp (𝟙_ (Center C)) B B' hk j (wordGate b k t))

/-- The isometry of the neutral chart bridge at the unit of the centre is `wordToRing`. -/
private theorem bridge_unit (hb : IsUnitCopies b) (h : 2 ≤ n * R) :
    adjoint (wordToRing B b) ∘L wordToRing B b = 1 ∧
      LinearMap.range (wordToRing B b : Words n R V →ₗ[ℂ] Ring) =
        ⨅ j, LinearMap.ker (unusedAt (𝟙_ (Center C)) (𝟙_ C) B B' b (show 1 ≤ n * R by omega) j :
          Ring →ₗ[ℂ] Ring) ∧
      ∀ {k r : ℕ} (hk : k + r = n * R)
        (t : Matrix (Fin k → Letter n R V) (Fin k → Letter n R V) ℂ) (j : Fin (n * R)) p q,
        gateAt B B' hk b t j (wordToRing B b (vec (fill hk j p q))) =
          ∑ p', t p p' • wordToRing B b (vec (fill hk j p' q)) := by
  have hf : traceForm (X := (𝟙_ (Center C)).1) (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) = 1 :=
    @traceForm_id_unit C _ _ _ _ _ _ hp hs
  obtain ⟨J, hr, -, -, hJ, -, hG⟩ := neutral_chart_bridge (𝟙_ (Center C)) (isUnitary C).prop_unit
    (𝟙_ C) B B' (𝟙 (𝟙_ C)) hf (fun g ↦ ⟨unitScalar g, (unitScalar_smul_id g).symm⟩)
    (Payload n R V) b hb (show 1 + (n * R - 1) = n * R by omega)
  -- the bridge compares the clock words of an arbitrary alphabet classically
  have hv (u : Fin (n * R) → Letter n R V)
      {i₁ : DecidableEq (Fin (n * R) → ClockLetter Unit (n * R))}
      {i₂ : DecidableEq (∀ i, Payload n R V (u i).1)} :
      (@PiLp.single 2 _ (Fibre n R V) i₁ _ (fun i ↦ (u i).1)
        (@EuclideanSpace.single _ ℂ _ i₂ (fun i ↦ (u i).2) 1)) = vec u := by
    congr!
  have hJ' : wordToRing B b = J.toContinuousLinearMap := by
    refine words_ext fun u ↦ ?_
    refine (wordToRing_single B b _ _).trans ((Category.id_comp _).symm.trans ?_)
    refine (hJ u).symm.trans ?_
    exact congrArg J (hv u)
  rw [hJ']
  refine ⟨?_, hr, fun hk t j p q ↦ ?_⟩
  · ext1 x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, adjoint_inner_right]
    exact J.inner_map_map y x
  · have := (hG hk t 0 j).2 p q
    simp only [zero_smul, add_zero] at this
    refine (congrArg _ (congrArg J (hv _).symm)).trans (this.trans ?_)
    exact Finset.sum_congr rfl fun p' _ ↦ congrArg (t p p' • J ·) (hv _)

open Classical in
/-- A gate on the state of a word changes the letters in its window by its matrix. -/
private theorem gateAt_vec (hb : IsUnitCopies b) (h : 2 ≤ n * R) {k r : ℕ} (hk : k + r = n * R)
    (t : Matrix (Fin k → Letter n R V) (Fin k → Letter n R V) ℂ) (j : Fin (n * R))
    (u : Fin (n * R) → Letter n R V) :
    gateAt B B' hk b t j (wordToRing B b (vec u)) =
      ∑ w, (if ∀ i, (∀ a, i ≠ window hk j a) → u i = w i then
        t (u ∘ window hk j) (w ∘ window hk j) else 0) • wordToRing B b (vec w) := by
  have hu := eq_fill hk j u u fun _ _ ↦ rfl
  conv_lhs => rw [hu, (bridge_unit B B' hb h).2.2 hk t j]
  rw [sum_fill hk j u fun p w ↦ t (u ∘ window hk j) p • wordToRing B b (vec w)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp

open Classical in
/-- Gates on one block, summed over the ring. -/
private theorem sum_gateAt_one (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (t : Fin (n * R) → Matrix (Fin 1 → Letter n R V) (Fin 1 → Letter n R V) ℂ)
    (u : Fin (n * R) → Letter n R V) :
    (∑ j : Fin (n * R), gateAt B B' (show 1 + (n * R - 1) = n * R by omega) b (t j) j)
        (wordToRing B b (vec u)) =
      ∑ w, (∑ j, if ∀ i, i ≠ j → u i = w i then t j ![u j] ![w j] else 0) •
        wordToRing B b (vec w) := by
  have hw (j : Fin (n * R)) (u : Fin (n * R) → Letter n R V) :
      u ∘ window (show 1 + (n * R - 1) = n * R by omega) j = ![u j] := by
    funext a
    fin_cases a
    exact congrArg u (window_zero j _ _)
  have ha (j i : Fin (n * R)) :
      (∀ a, i ≠ window (show 1 + (n * R - 1) = n * R by omega) j a) ↔ i ≠ j := by
    rw [Fin.forall_fin_one]
    exact not_congr (by rw [show window _ j 0 = j from window_zero j _ _])
  rw [sum_apply]
  simp only [gateAt_vec B B' hb h, hw, ha, Finset.sum_smul]
  exact Finset.sum_comm

open Classical in
/-- Gates on two neighbouring blocks, summed over the ring. The last window is the seam. For two
blocks there are two windows, one for each order of the blocks. -/
private theorem sum_gateAt_two (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (t : Matrix (Fin 2 → Letter n R V) (Fin 2 → Letter n R V) ℂ)
    (u : Fin (n * R) → Letter n R V) :
    (∑ j : Fin (n * R), gateAt B B' (show 2 + (n * R - 2) = n * R by omega) b t j)
        (wordToRing B b (vec u)) =
      ∑ w, (∑ j, if ∀ i, i ≠ j → i ≠ finRotate (n * R) j → u i = w i then
        t ![u j, u (finRotate (n * R) j)] ![w j, w (finRotate (n * R) j)] else 0) •
          wordToRing B b (vec w) := by
  have hw (j : Fin (n * R)) (u : Fin (n * R) → Letter n R V) :
      u ∘ window (show 2 + (n * R - 2) = n * R by omega) j =
        ![u j, u (finRotate (n * R) j)] := by
    funext a
    fin_cases a
    · exact congrArg u (window_zero j _ _)
    · exact congrArg u (window_one j _ _)
  have ha (j i : Fin (n * R)) :
      (∀ a, i ≠ window (show 2 + (n * R - 2) = n * R by omega) j a) ↔
        i ≠ j ∧ i ≠ finRotate (n * R) j := by
    rw [Fin.forall_fin_two]
    exact and_congr (not_congr (by rw [show window _ j 0 = j from window_zero j _ _]))
      (not_congr (by rw [show window _ j 1 = finRotate _ j from window_one j _ _]))
  rw [sum_apply]
  simp only [gateAt_vec B B' hb h, hw, ha, and_imp, Finset.sum_smul]
  exact Finset.sum_comm

/-- The gates of the selector pair restrict to the clock selector on words. -/
private theorem selector_comp (hb : IsUnitCopies b) (h : 2 ≤ n * R) (δ : ℝ) :
    (∑ j : Fin (n * R), gateAt B B' (show 2 + (n * R - 2) = n * R by omega) b
        (selectorPair δ) j) ∘L wordToRing B b =
      wordToRing B b ∘L clockSelector δ (F := Fibre n R V) (M := fun e ↦ Fibre n R V e.src)
        (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ pairMap e.1.2.1) := by
  classical
  refine comp_eq_of_matrix _ _ _ fun u ↦ (sum_gateAt_two B B' hb h _ u).trans ?_
  refine Finset.sum_congr rfl fun w _ ↦ congrArg (· • _) ?_
  exact (inner_clockSelector h δ u w).symm

/-- The gates of the mark cost and of the hopping pair restrict to the mark hopping on words, up to
the scalar `N⁻²`. -/
private theorem hopping_comp (hb : IsUnitCopies b) (h : 2 ≤ n * R) :
    ((∑ j : Fin (n * R), gateAt B B' (show 1 + (n * R - 1) = n * R by omega) b markSite j) +
        ∑ j : Fin (n * R), gateAt B B' (show 2 + (n * R - 2) = n * R by omega) b hoppingPair j) ∘L
          wordToRing B b =
      wordToRing B b ∘L (markHopping (F := Fibre n R V) (fun _ ↦ 1) (fun e ↦ pairMap e.1.2.1) -
        ((((n * R : ℕ) : ℝ) ^ 2)⁻¹ : ℂ) • 1) := by
  classical
  refine comp_eq_of_matrix _ _ _ fun u ↦ ?_
  rw [add_apply, sum_gateAt_one B B' hb h (fun _ ↦ markSite), sum_gateAt_two B B' hb h,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← add_smul]
  refine congrArg (· • _) ?_
  rw [sub_apply, inner_sub_right, smul_apply, one_apply_eq_self, inner_smul_right, inner_vec]
  refine eq_sub_of_add_eq ?_
  rw [mul_ite, mul_one, mul_zero]
  exact (inner_markHopping h u w).symm

/-- The gates of the one-site matrices of the program restrict to the program on words. -/
private theorem program_comp [DecidableEq V] (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    (∑ j : Fin (n * R), gateAt B B' (show 1 + (n * R - 1) = n * R by omega) b
        (programSite K j) j) ∘L wordToRing B b =
      wordToRing B b ∘L blockDiag (program (((n * R : ℕ) : ℝ) ^ 2)⁻¹ K) := by
  classical
  refine comp_eq_of_matrix _ _ _ fun u ↦ (sum_gateAt_one B B' hb h (programSite K) u).trans ?_
  refine Finset.sum_congr rfl fun w _ ↦ congrArg (· • _) ?_
  exact (inner_program K u w).symm

omit [IsStandard B B'] hs in
/-- The clock Hamiltonian of the ring, sorted by the weights of its gates. -/
private theorem clockHamiltonian_expand [DecidableEq V] (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' b h K =
      ((((n * R : ℕ) : ℝ) ^ 2) ^ 54) •
          ((∑ j : Fin (n * R),
            unusedAt (𝟙_ (Center C)) (𝟙_ C) B B' b (show 1 ≤ n * R by omega) (j : ℤ)) +
          ∑ j : Fin (n * R), gateAt B B' (show 2 + (n * R - 2) = n * R by omega) b
            (selectorPair (((n * R : ℕ) : ℝ) ^ 2)⁻¹) j) +
        ((((n * R : ℕ) : ℝ) ^ 2) ^ 20) •
          (((∑ j : Fin (n * R), gateAt B B' (show 1 + (n * R - 1) = n * R by omega) b markSite j) +
            ∑ j : Fin (n * R), gateAt B B' (show 2 + (n * R - 2) = n * R by omega) b
              hoppingPair j) -
            (2 * (1 - (clockNorm (n * R))⁻¹) - (((n * R : ℕ) : ℝ) ^ 2)⁻¹) • 1) +
        ∑ j : Fin (n * R), gateAt B B' (show 1 + (n * R - 1) = n * R by omega) b
          (programSite K j) j := by
  have hN : ((n * R : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n * R ≠ 0)
  have hc (c : ℝ) : ((c / ((n * R : ℕ) : ℝ) : ℝ) : ℂ) • ((n * R) • (1 : Ring →L[ℂ] Ring)) =
      (c : ℂ) • 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_mul_cancel₀ _ hN]
  have hsub {k r : ℕ} (hk : k + r = n * R) (j : ℤ) (S T : tensorPow B k ⟶ tensorPow B k) :
      arcOp (𝟙_ (Center C)) B B' hk j (S - T) =
        arcOp (𝟙_ (Center C)) B B' hk j S - arcOp (𝟙_ (Center C)) B B' hk j T := by
    rw [eq_sub_iff_add_eq, ← arcOp_add, sub_add_cancel]
  simp only [gateAt, unusedAt, clockHamiltonian, clockSiteTerm, clockBondTerm, arcOp_add,
    arcOp_smul, hsub, arcOp_id, ringOp_add, ringOp_smul, ringOp_sub, ringOp_id,
    Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Complex.coe_smul]
  simp only [hc, smul_add, smul_sub]
  abel

end Gates

/-- The words of decorated letters embed isometrically in the neutral ring, onto the states without
unused blocks, and the clock Hamiltonian of the ring restricts to the clock Hamiltonian on words.
`module: ring-clock-transport.transport` -/
theorem clockHamiltonian_comp_wordToRing {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (B B' : C)
    [ExactPairing B B'] [IsStandard B B']
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)]
    {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {b : Letter n R V → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    let J := wordToRing B b
    let P : ℤ → RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) →L[ℂ]
        RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) :=
      fun j ↦ unusedAt (𝟙_ (Center C)) (𝟙_ C) B B' b (show 1 ≤ n * R by omega) j
    adjoint J ∘L J = 1 ∧
      LinearMap.range (J : Words n R V →ₗ[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) =
        ⨅ j, LinearMap.ker (P j : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) →ₗ[ℂ]
          RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) ∧
      clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' b h K ∘L J = J ∘L wordHamiltonian K := by
  classical
  intro J P
  obtain ⟨hJ, hr, -⟩ := bridge_unit B B' hb h
  refine ⟨hJ, hr, ?_⟩
  have hP (j : ℤ) : P j ∘L J = 0 := by
    ext1 x
    have hx : J x ∈ ⨅ j, LinearMap.ker (P j : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) →ₗ[ℂ]
        RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) := hr ▸ ⟨x, rfl⟩
    exact Submodule.mem_iInf _ |>.1 hx j
  have hC := selector_comp B B' hb h
  have hG := hopping_comp B B' hb h
  have hB := program_comp B B' hb h K
  have hP' : (∑ j : Fin (n * R),
      unusedAt (𝟙_ (Center C)) (𝟙_ C) B B' b (show 1 ≤ n * R by omega) (j : ℤ)) ∘L J = 0 := by
    ext1 x
    rw [ContinuousLinearMap.comp_apply, sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ DFunLike.congr_fun (hP j) x
  rw [clockHamiltonian_expand, add_comp, add_comp, smul_comp, smul_comp, add_comp, sub_comp, hP',
    hC, hB, hG, wordHamiltonian]
  ext1 x
  have hδ (y : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) :
      ((((n * R : ℕ) : ℝ) ^ 2)⁻¹ : ℂ) • y = (((n * R : ℕ) : ℝ) ^ 2)⁻¹ • y := by
    rw [← Complex.coe_smul]
    push_cast
    rfl
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    one_apply_eq_self, map_add, map_sub, map_smul, map_smul_of_tower, zero_add, hδ]
  module

/-! ### An example on two blocks -/

section Example

variable {V : Type} [Fintype V] (x y : Option V)

/-- The mark is on the first of two sites. -/
private def markFirst : Fin (2 * 1) → Letter 2 1 V := ![idleLetter True x, idleLetter False y]

/-- The mark is on the second of two sites. -/
private def markSecond : Fin (2 * 1) → Letter 2 1 V := ![idleLetter False x, idleLetter True y]

/-- No clock move starts or ends at the pair `(R, B⁰)`, so the selector has no hop. -/
private theorem selectorPair_hop (δ : ℝ) (p q : Fin 2 → Letter 2 1 V) (hpq : p ≠ q)
    (h : ((p 0).1 = .R ∧ (p 1).1 = .B0 ()) ∨ ((q 0).1 = .R ∧ (q 1).1 = .B0 ())) :
    selectorPair δ p q = 0 := by
  have hto (a) : ¬ ClockLetter.Move (Q := Unit) (n := 2 * 1) a (.R, .B0 ()) := nofun
  have hfrom (a) : ¬ ClockLetter.Move (Q := Unit) (n := 2 * 1) (.R, .B0 ()) a := nofun
  rw [selectorPair]
  dsimp only
  rw [ite_eq_right fun h' ↦ hpq h'.1]
  simp only [Nat.cast_zero, zero_add]
  refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hm : ClockLetter.Move ((z 0).1, (z 1).1) b
  swap
  · exact ite_eq_right hm
  rw [ite_eq_left hm]
  have hr (r : Fin 2 → Letter 2 1 V) (hr : (r 0).1 = .R ∧ (r 1).1 = .B0 ()) :
      ((r 0).1, (r 1).1) ≠ b ∧ r ≠ z := by
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [hr.1, hr.2] at hm
      exact hto _ hm
    · rintro rfl
      rw [hr.1, hr.2] at hm
      exact hfrom _ hm
  rcases h with h | h <;> simp [hr _ h]

/-- The hop of the mark from the first to the second of two sites, along either bond. -/
private theorem word_hop [DecidableEq V] (K : EuclideanSpace ℂ (Fin (2 * 1) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (2 * 1) → Option V)) :
    ⟪vec (markSecond x y), wordHamiltonian K (vec (markFirst x y))⟫_ℂ = -2 * 4 ^ 20 := by
  classical
  have hne (j : Fin 2) : markFirst x y j ≠ markSecond x y j := fun h ↦ by
    revert h
    fin_cases j <;> exact fun h ↦ by
      simpa [markFirst, markSecond, idleLetter] using congrArg Sigma.fst h
  have huw : markFirst x y ≠ markSecond x y := fun h ↦ hne 0 (congrFun h 0)
  have hone (j : Fin 2) : ¬ ∀ i, i ≠ j → markFirst x y i = markSecond x y i := fun h ↦
    hne (finRotate 2 j) (h _ (finRotate_ne_self le_rfl j))
  have htwo (j : Fin 2) : ∀ i : Fin 2, i ≠ j → i ≠ finRotate 2 j →
      markFirst x y i = markSecond x y i := fun i hj hk ↦
    absurd ((by decide : ∀ j i : Fin 2, i ≠ j → i = finRotate 2 j) j i hj) hk
  have hC := inner_clockSelector (by decide) (((2 * 1 : ℕ) : ℝ) ^ 2)⁻¹ (markFirst x y)
    (markSecond x y)
  have hG := inner_markHopping (by decide) (markFirst x y) (markSecond x y)
  have hB := inner_program K (markFirst x y) (markSecond x y)
  have h0 : ⟪vec (markSecond x y), vec (markFirst x y)⟫_ℂ = 0 := by
    rw [PiLp.inner_single_left, PiLp.single_eq_of_ne, inner_zero_right]
    exact fun h ↦ absurd (congrFun h 0) (by simp [markFirst, markSecond, idleLetter])
  have hp (j : Fin 2) : hoppingPair (n := 2) (R := 1)
      ![markFirst x y j, markFirst x y (finRotate 2 j)]
      ![markSecond x y j, markSecond x y (finRotate 2 j)] = -1 := by
    fin_cases j
    · change hoppingPair (n := 2) (R := 1) ![idleLetter True x, idleLetter False y]
        ![idleLetter False x, idleLetter True y] = -1
      simp [hoppingPair, idleLetter, payloadLength]
    · change hoppingPair (n := 2) (R := 1) ![idleLetter False y, idleLetter True x]
        ![idleLetter True y, idleLetter False x] = -1
      simp [hoppingPair, idleLetter, payloadLength]
  have hs (j : Fin 2) : selectorPair (n := 2) (R := 1) (((2 * 1 : ℕ) : ℝ) ^ 2)⁻¹
      ![markFirst x y j, markFirst x y (finRotate 2 j)]
      ![markSecond x y j, markSecond x y (finRotate 2 j)] = 0 := by
    refine selectorPair_hop _ _ _ (fun h ↦ hne j (congrFun h 0)) ?_
    fin_cases j
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  have hC' := hC.trans (Finset.sum_eq_zero fun j _ ↦ (ite_eq_left (htwo j)).trans (hs j))
  have hB' := hB.trans (Finset.sum_eq_zero fun j _ ↦ ite_eq_right (hone j))
  have hG' := hG.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_eq_zero fun j _ ↦ ite_eq_right (hone j))
    (Finset.sum_congr rfl fun j _ ↦ (ite_eq_left (htwo j)).trans (hp j))) (ite_eq_right huw))
  rw [wordHamiltonian]
  simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, inner_add_right,
    ← Complex.coe_smul, inner_smul_right, inner_sub_right, h0]
  rw [hC', hB', hG']
  simp
  norm_num

-- In finite-dimensional Hilbert spaces, on two blocks: the clock Hamiltonian moves the mark from
-- the first block to the second with the amplitude `-2 s ^ 20`, `s = 4`, one unit from each bond.
example [DecidableEq V] (K : EuclideanSpace ℂ (Fin (2 * 1) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (2 * 1) → Option V)) :
    ∃ (B B' : GradedHilb Unit) (_ : ExactPairing B B') (_ : IsStandard B B')
      (_ : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)))
      (b : Letter 2 1 V → (𝟙_ (GradedHilb Unit) ⟶ B)),
      let e (u) : RingSpace (𝟙_ (Center (GradedHilb Unit))) (𝟙_ _) B (2 * 1) :=
        unitWord b (2 * 1) u
      IsUnitCopies b ∧ ⟪e (markSecond x y), clockHamiltonian (𝟙_ (Center _)) (𝟙_ _) B B' b
        (by decide) K (e (markFirst x y))⟫_ℂ = -2 * 4 ^ 20 := by
  classical
  obtain ⟨B, B', hB, hB', b, hb⟩ := GradedHilb.exists_isUnitCopies (Letter 2 1 V)
  let hu : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)) := exactPairingUnit
  have : IsStandard (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)) :=
    isStandard_tensorUnit
  refine ⟨B, B', hB, hB', hu, b, hb, ?_⟩
  obtain ⟨hJ, -, hH⟩ := clockHamiltonian_comp_wordToRing B B' hb (by decide) K
  have he (u : Fin (2 * 1) → Letter 2 1 V) := wordToRing_single B b _ fun i ↦ (u i).2
  refine Eq.trans ?_ (word_hop x y K)
  refine (congrArg₂ (fun v w ↦ ⟪v, clockHamiltonian (𝟙_ (Center _)) (𝟙_ _) B B' b
    (by decide) K w⟫_ℂ) (he _) (he _)).symm.trans ?_
  refine (congrArg (inner ℂ _) (DFunLike.congr_fun hH _)).trans ?_
  rw [ContinuousLinearMap.comp_apply, ← adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hJ,
    one_apply_eq_self]
  rfl

end Example

end CategoryTheory.Center
