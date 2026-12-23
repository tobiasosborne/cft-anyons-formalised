/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockOperator
public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Results.Carrier.OneMarkRotation
public import CftAnyons.Results.Carrier.SectorClockChart.Arcs
public import CftAnyons.Results.Carrier.SectorClockChart.Pieces

/-!
# The idle words and the hop

Module `sector-clock-chart`. The idle word read from the mark and turned to its cell is the word
with the data in their order on the ring. The hop moves the mark to the next cell, and across the
seam it gives the inverse of the inverse twist.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  [Fintype Q] [DecidableEq Q]
  (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
  [ExactPairing X X'] [IsStandard X X']
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)

/-- The word with one charged letter in the cell `j` is the word read from the mark, turned by `j`
cells. -/
private theorem ringRotation_pow_markWord_id {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (X X' : C) [ExactPairing X X'] [IsStandard X X'] {b : C}
    (c : b ⟶ X) {N : ℕ} [NeZero N] (f : z.1 ⟶ b) (j : Fin N) (u : Fin N → (𝟙_ C ⟶ X)) :
    (ringRotation z X X' N ^ (j : ℕ))
        (f ≫ markWord c id N 0 fun i ↦ u ((finRotate N ^ (j : ℕ)) i)) =
      f ≫ markWord c id N j u := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := j.isLt; omega⟩
  refine (ringRotation_pow_comp_markWord_zero z hz X X' c id f j _).trans ?_
  refine congrArg (fun w ↦ f ≫ markWord c id (M + 1) j w) (funext fun i ↦ congrArg u ?_)
  rw [inv_pow]
  exact (finRotate (M + 1) ^ (j : ℕ)).apply_symm_apply i

omit [DecidableEq V] [Fintype Q] [DecidableEq Q] [Fintype V] in
include hz in
/-- The idle word with the data in their order on the ring. -/
theorem ringRotation_pow_idleWord [NeZero (n * R)] (q : Q) (j : Fin (n * R))
    (d : Fin (n * R) → Option V) (f : z.1 ⟶ T.mark q) :
    (ringRotation z X X' (n * R) ^ (j : ℕ)) (f ≫
      markWord (v ⟨.B0 q, ⟨fun _ ↦ d ((finRotate (n * R) ^ (j : ℕ)) 0), trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.R, ⟨fun _ ↦ d ((finRotate (n * R) ^ (j : ℕ)) i), trivial⟩⟩) =
      f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ d j, trivial⟩⟩)
        (fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩) (n * R) j id := by
  have h0 : (finRotate (n * R) ^ (j : ℕ)) 0 = j :=
    Fin.ext (by rw [val_finRotate_pow]; simp [Nat.mod_eq_of_lt j.isLt])
  rw [h0]
  exact (ringRotation_pow_markWord_id z hz X X' _ f j fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩).trans
    (congrArg (f ≫ ·) (markWord_id_comp (v ⟨.B0 q, ⟨fun _ ↦ d j, trivial⟩⟩)
      (fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩) j id).symm)

include hz in
omit [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] in
/-- A full turn of a state whose coefficient is an eigenvector of the inverse twist. -/
private theorem ringRotation_pow_self {b : C} {N : ℕ} (hN : 0 < N)
    (f : z.1 ⟶ b) (W : b ⟶ tensorPow X N) {τ : ℂ} (hτ : τ ≠ 0)
    (hf : inverseTwist z a' ≫ f = τ • f) :
    (ringRotation z X X' N ^ N) (f ≫ W) = τ⁻¹ • (f ≫ W) := by
  let U : (z.1 ⟶ tensorPow X N) →ₗ[ℂ] (z.1 ⟶ tensorPow X N) :=
    (ringRotation z X X' N ^ N).toLinearMap
  let A : (z.1 ⟶ tensorPow X N) →ₗ[ℂ] (z.1 ⟶ tensorPow X N) :=
    Linear.leftComp ℂ _ (inverseTwist z a')
  have hAU : A * U = 1 := LinearMap.ext (inverseTwist_comp_ringRotation_pow z hz a' X X' N hN)
  have hUA : U (A (f ≫ W)) = f ≫ W :=
    LinearMap.congr_fun (mul_eq_one_comm.1 hAU) (f ≫ W)
  have hA : A (f ≫ W) = τ • (f ≫ W) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hf, Linear.smul_comp]
  rw [hA, map_smul] at hUA
  exact (eq_inv_smul_iff₀ hτ).2 hUA

include hz hv in
omit [DecidableEq V] [Fintype Q] [DecidableEq Q] in
/-- The hop gate on the idle word at the cell `j`. The mark moves to the next cell, and across the
seam the state gets the inverse of the eigenvalue of the inverse twist. -/
private theorem arcOp_hopGate_idleWord (h : 2 + (n * R - 2) = n * R) (q : Q)
    (j : Fin (n * R)) (d : Fin (n * R) → Option V) (f : z.1 ⟶ T.mark q) {τ : ℂ} (hτ : τ ≠ 0)
    (hf : inverseTwist z a' ≫ f = τ • f) :
    arcOp z X X' h ((j : ℕ) : ℤ) (hopGate v q) (f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ d j, trivial⟩⟩)
        (fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩) (n * R) j id) =
      (if (j : ℕ) + 1 = n * R then τ⁻¹ else 1 : ℂ) •
        (f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ d (finRotate (n * R) j), trivial⟩⟩)
          (fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩) (n * R) (finRotate (n * R) j) id) := by
  have : NeZero (n * R) := j.neZero
  let W (e : Fin (n * R) → Option V) : z.1 ⟶ tensorPow X (n * R) :=
    f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ e 0, trivial⟩⟩) id (n * R) 0
      fun i ↦ v ⟨.R, ⟨fun _ ↦ e i, trivial⟩⟩
  have hW (i : Fin (n * R)) := ringRotation_pow_idleWord z hz X X' (v := v) q i d f
  have hop (e : Fin (n * R) → Option V) : arcOp z X X' h 0 (hopGate v q) (W e) =
      ringRotation z X X' (n * R) (W fun i ↦ e (finRotate (n * R) i)) := by
    have h1 : finRotate (n * R) 0 = ⟨1, by omega⟩ := Fin.ext (by
      rw [val_finRotate]
      simp [Nat.mod_eq_of_lt (show 1 < n * R by omega)])
    have hl : finRotate (n * R) ⟨n * R - 1, by omega⟩ = 0 := Fin.ext (by
      rw [val_finRotate]
      simp [show n * R - 1 + 1 = n * R by omega])
    refine arcOp_markWord_hop z X X' hz h _ _ _ _ _ ?_ (fun i hi hi' ↦ ?_) f
    · have key (a b a' b' : Option V) (ha : a' = a) (hb : b' = b) :
          letterPair (v ⟨.B0 q, ⟨fun _ ↦ a, trivial⟩⟩) (v ⟨.R, ⟨fun _ ↦ b, trivial⟩⟩) ≫
              hopGate v q = ((ρ_ (T.mark q)).hom ≫ (λ_ (T.mark q)).inv) ≫
            letterPair (v ⟨.R, ⟨fun _ ↦ a', trivial⟩⟩) (v ⟨.B0 q, ⟨fun _ ↦ b', trivial⟩⟩) := by
        rw [ha, hb]
        exact letterPair_comp_hopGate hv q a b
      exact key _ _ _ _ (congrArg e hl) (congrArg e h1)
    · have : finRotate (n * R) ⟨i, by omega⟩ = ⟨i + 1, hi'⟩ :=
        Fin.ext (by rw [val_finRotate]; exact Nat.mod_eq_of_lt hi')
      let r (a : Option V) : 𝟙_ C ⟶ X := v ⟨.R, ⟨fun _ ↦ a, trivial⟩⟩
      exact congrArg r (congrArg e this)
  replace hW (i : Fin (n * R)) : (ringRotation z X X' (n * R) ^ (i : ℕ))
      (W fun t ↦ d ((finRotate (n * R) ^ (i : ℕ)) t)) = _ := hW i
  rw [← hW j, arcOp_ringRotation_pow z X X' hz a' h _ j j, sub_self, Fin.val_zero, Nat.cast_zero,
    ← hW (finRotate (n * R) j)]
  refine (congrArg (ringRotation z X X' (n * R) ^ (j : ℕ)) 
    (hop fun t ↦ d ((finRotate (n * R) ^ (j : ℕ)) t))).trans ?_
  rw [← mul_apply_eq_comp, ← pow_succ]
  have hs (i) : (finRotate (n * R) ^ (j : ℕ)) (finRotate (n * R) i) =
      (finRotate (n * R) ^ (finRotate (n * R) j : ℕ)) i := by
    apply Fin.ext
    rw [val_finRotate_pow, val_finRotate_pow, val_finRotate, val_finRotate]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
    congr 1
    omega
  simp only [hs]
  split_ifs with hj
  · have h0 : (finRotate (n * R) j : ℕ) = 0 := by rw [val_finRotate, hj, Nat.mod_self]
    rw [h0, pow_zero, hj]
    exact ringRotation_pow_self z hz a' X X' (by omega) f _ hτ hf
  · have h1 : (finRotate (n * R) j : ℕ) = j + 1 := by
      rw [val_finRotate, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    rw [h1, one_smul]

/-- The component of a vector with one entry, read in the space that contains all summands. -/
private theorem coe_single_apply {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (F : ι → Submodule ℂ E) {a b : ι} (hab : a = b) (φ : F a) :
    ((PiLp.single 2 a φ : PiLp 2 fun i ↦ F i) b : E) = φ := by
  subst hab
  rw [PiLp.single_eq_same]

/-- A hop edge from the idle word at `j` moves the mark at `j`. -/
private theorem hopEdge_idle {Q : Type*} {N : ℕ} (e : HopEdge Q N) (q : Q) (j : Fin N)
    (he : e.src = clockPathWord q j .idle) :
    e.1.2.1 = j ∧ e.1.2.2 = q ∧ e.tgt = clockPathWord q (finRotate N j) .idle := by
  have : NeZero N := j.neZero
  have key (t i : Fin N) : ((t - i : Fin N) : ℕ) = 0 ↔ t = i := by
    rw [← sub_eq_zero (a := t), Fin.ext_iff, Fin.val_zero]
  have h₁ : clockPathWord q j .idle e.1.2.1 = .B0 e.1.2.2 := he ▸ e.2.1
  simp only [clockPathWord, key] at h₁
  split_ifs at h₁ with hj
  cases h₁
  refine ⟨hj, rfl, funext fun t ↦ ?_⟩
  have hne := e.site_ne_next
  change replacePair e.src e.1.2.1 (.R, .B0 e.1.2.2) t = _
  rw [he]
  simp only [replacePair, Function.update_apply, clockPathWord, key, hj] at hne ⊢
  split_ifs <;> simp_all

omit [Fintype Q] in
include hz hv in
/-- The hop of the idle words in coordinates in which the sparse words are the words on the ring. -/
theorem sectorHop_idle (h : 2 ≤ n * R) (q : Q)
    (Θ : ∀ j : Fin (n * R), wordSector z a' X v (clockPathWord q j .idle) ≃ₗᵢ[ℂ]
      HomSpace z.1 a' (T.mark q) ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hΘ : ∀ (j : Fin (n * R)) (f : z.1 ⟶ T.mark q) (d : Fin (n * R) → Option V),
      EuclideanSpace.single d (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) →
      ((Θ j).symm ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] EuclideanSpace.single d (1 : ℂ)) :
        RingSpace z a' X (n * R)) = f ≫
      markWord (v ⟨.B0 q, ⟨fun _ ↦ d j, trivial⟩⟩)
        (fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩) (n * R) j id)
    (e : HopEdge Q (n * R)) (j : Fin (n * R)) (he : e.src = clockPathWord q j .idle)
    (f : z.1 ⟶ T.mark q) (τ : ℂ) (hτ : τ ≠ 0) (hf : inverseTwist z a' ≫ f = τ • f)
    (x : EuclideanSpace ℂ (Fin (n * R) → Option V)) (hx : x ∈ sparsePrefixSpace n R V (n * R)) :
    (blockOp (F := fun w ↦ wordSector z a' X v w) e.src e.tgt (sectorHop z a' X X' v h e)
      (PiLp.single 2 (clockPathWord q j .idle)
        ((Θ j).symm ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] x))) :
        PiLp 2 fun w ↦ wordSector z a' X v w) (clockPathWord q (finRotate (n * R) j) .idle) =
      (Θ (finRotate (n * R) j)).symm ((if (j : ℕ) + 1 = n * R then τ⁻¹ else 1 : ℂ) •
        ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] x)) := by
  obtain ⟨hj, hq, ht⟩ := hopEdge_idle e q j he
  let c : ℂ := if (j : ℕ) + 1 = n * R then τ⁻¹ else 1
  let G : RingSpace z a' X (n * R) →L[ℂ] RingSpace z a' X (n * R) :=
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ) (hopGate v q))
  let ι := TensorProduct.mk ℂ (HomSpace z.1 a' (T.mark q))
    (EuclideanSpace ℂ (Fin (n * R) → Option V)) f
  let S (i : Fin (n * R)) : EuclideanSpace ℂ (Fin (n * R) → Option V) →ₗ[ℂ]
      RingSpace z a' X (n * R) :=
    (wordSector z a' X v _).subtype ∘ₗ (Θ i).symm.toLinearEquiv.toLinearMap ∘ₗ ι
  have hgate : G ((Θ j).symm (ι x)) = (Θ (finRotate (n * R) j)).symm (c • ι x) := by
    let S' := c • S (finRotate (n * R) j)
    have key : Set.EqOn (G.toLinearMap ∘ₗ S j) S' (sparsePrefixSpace n R V (n * R)) := by
      refine LinearMap.eqOn_span' fun x hx ↦ ?_
      have hx' : x ∈ sparsePrefixSpace n R V (n * R) := Submodule.subset_span hx
      obtain ⟨d, rfl, -⟩ := hx
      refine (congrArg G (hΘ j f d hx')).trans (Eq.trans ?_ (congrArg (c • ·) (hΘ _ f d hx')).symm)
      exact arcOp_hopGate_idleWord z hz a' X X' hv _ q j d f hτ hf
    rw [map_smul]
    exact key hx
  refine Subtype.ext ?_
  rw [blockOp_apply, coe_single_apply _ ht]
  have hsrc := coe_single_apply (fun w ↦ wordSector z a' X v w) he.symm ((Θ j).symm (ι x))
  have hval : ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (e.1.2.1 : ℕ)
      (hopGate v e.1.2.2)) ((PiLp.single 2 (clockPathWord q j .idle) ((Θ j).symm (ι x)) :
        PiLp 2 fun w ↦ wordSector z a' X v w) e.src) =
          (Θ (finRotate (n * R) j)).symm (c • ι x) := by
    rw [hsrc, hj, hq]
    exact hgate
  refine (congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨_, ?_⟩)).trans hval
  refine Set.mem_of_eq_of_mem hval ?_
  rw [ht]
  exact Subtype.property _

end CategoryTheory.Center
