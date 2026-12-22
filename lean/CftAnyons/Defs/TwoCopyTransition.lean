/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.VonNeumannTensor
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two-copy transitions of a net on the circle

A two-copy transition is a unitary from the space of a net to two copies of it, which takes the
algebra on the left of a point to the first copy and the algebra on the right to the second. It
is built from the spatial split of the net.
-/

@[expose] public section

open Set OnePoint

namespace CftAnyons

open scoped HilbertTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace CircleNet

/-- For two arcs with disjoint closures a unitary identifies the products `a * b` of members of
their algebras with `a ⊗ b`. `db: circle-net-spatial-split` -/
def HasSpatialSplit (A : CircleNet H) : Prop :=
  ∀ I₁ I₂ : ProperArc,
    Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))) →
    ∃ W : H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ a ∈ A.algebras I₁, ∀ b ∈ A.algebras I₂,
      W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b

/-- A two-copy transition at centre `x` and radius `r`, in turns. Its shoulders have outer distance
`1 / 8` from the centre. `db: circle-net-two-copy-transition` -/
structure IsTwoCopyTransition (A : CircleNet H) (x r : ℝ) (h₀ : 0 < r) (h₁ : r < 1 / 8)
    (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) : Prop where
  /-- The left shoulder goes to the first copy. -/
  left : ∀ a ∈ A.algebras (.ofTurnIoo (x - 1 / 8) (x - r) (by linarith) (by linarith)),
    W.conjStarAlgEquiv a = HilbertTensor.map a 1
  /-- The right shoulder goes to the second copy. -/
  right : ∀ a ∈ A.algebras (.ofTurnIoo (x + r) (x + 1 / 8) (by linarith) (by linarith)),
    W.conjStarAlgEquiv a = HilbertTensor.map 1 a
  /-- The middle goes to the tensor product of its two copies. -/
  middle : ∀ a ∈ A.algebras (.ofTurnIoo (x - r) (x + r) (by linarith) (by linarith)),
    W.conjStarAlgEquiv a ∈ vonNeumannTensor
      (A.algebras (.ofTurnIoo (x - r) (x + r) (by linarith) (by linarith)))
      (A.algebras (.ofTurnIoo (x - r) (x + r) (by linarith) (by linarith)))

/-- The algebra of an arc in the left shoulder goes to the first copy.
`db: circle-net-two-copy-transition` -/
theorem IsTwoCopyTransition.left_of_subset {A : CircleNet H} {x r : ℝ} {h₀ : 0 < r}
    {h₁ : r < 1 / 8} {W : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW : A.IsTwoCopyTransition x r h₀ h₁ W)
    {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x - 1 / 8) (x - r))
    {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) : W.conjStarAlgEquiv a = HilbertTensor.map a 1 :=
  hW.left a (A.algebras.monotone hI ha)

/-- The algebra of an arc in the right shoulder goes to the second copy.
`db: circle-net-two-copy-transition` -/
theorem IsTwoCopyTransition.right_of_subset {A : CircleNet H} {x r : ℝ} {h₀ : 0 < r}
    {h₁ : r < 1 / 8} {W : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW : A.IsTwoCopyTransition x r h₀ h₁ W)
    {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x + r) (x + 1 / 8))
    {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) : W.conjStarAlgEquiv a = HilbertTensor.map 1 a :=
  hW.right a (A.algebras.monotone hI ha)

end CircleNet

/-! ### The trivial net -/

private theorem conj_mul_eq_map (W : ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ) (a b : ℂ →L[ℂ] ℂ) :
    W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b := by
  have hs (a : ℂ →L[ℂ] ℂ) : ∃ z : ℂ, a = z • 1 := ⟨a 1, by ext; simp⟩
  obtain ⟨α, rfl⟩ := hs a
  obtain ⟨β, rfl⟩ := hs b
  have h : (α • (1 : ℂ →L[ℂ] ℂ)) * (β • 1) = (α * β) • 1 := by ext; simp [mul_comm]
  rw [h, _root_.map_smul, map_one]
  refine HilbertTensor.ext_tmul fun x y ↦ ?_
  simp only [HilbertTensor.map_tmul, smul_apply, one_apply_eq_self, _root_.map_smul,
    smul_smul]
  rw [mul_comm]

/-- The trivial net is spatially split. `db: circle-net-spatial-split` -/
theorem trivialCircleNet_hasSpatialSplit : trivialCircleNet.HasSpatialSplit :=
  fun _ _ _ ↦ ⟨HilbertTensor.lid.symm, fun a _ b _ ↦ conj_mul_eq_map _ a b⟩

/-- Every unitary is a two-copy transition of the trivial net, at every centre and radius.
`db: circle-net-two-copy-transition` -/
theorem trivialCircleNet_isTwoCopyTransition (x r : ℝ) (h₀ : 0 < r) (h₁ : r < 1 / 8)
    (W : ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ) : trivialCircleNet.IsTwoCopyTransition x r h₀ h₁ W where
  left a _ := by simpa using conj_mul_eq_map W a 1
  right a _ := by simpa using conj_mul_eq_map W 1 a
  middle _ _ := mem_vonNeumannAlgebra_complex_tensor _ _

/-! ### A net that is not spatially split -/

/-- The algebras of two arcs with disjoint closures share no projection other than `0` and `1`. -/
private theorem shared_projection_impossible {A : CircleNet H} (h : A.HasSpatialSplit)
    {I₁ I₂ : ProperArc}
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {p : H →L[ℂ] H} (h₁ : p ∈ A.algebras I₁) (h₂ : p ∈ A.algebras I₂)
    {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) (hpx : p x = x) (hpy : p y = 0) : False := by
  obtain ⟨W, hW⟩ := h I₁ I₂ hd
  have hp : HilbertTensor.map p 1 = HilbertTensor.map 1 p := by
    rw [← hW p h₁ 1 (one_mem _), ← hW 1 (one_mem _) p h₂, mul_one, one_mul]
  have ht := congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (HilbertTensor.tmul x y)) hp
  simp only [HilbertTensor.map_tmul, hpx, hpy, one_apply_eq_self, map_zero] at ht
  simpa [hx, hy] using congrArg norm ht

private abbrev Two := EuclideanSpace ℂ Bool

private noncomputable def e (i : Bool) : Two := EuclideanSpace.single i 1

private noncomputable def p : Two →L[ℂ] Two := InnerProductSpace.rankOne ℂ (e false) (e false)

private noncomputable def diagonal : VonNeumannAlgebra Two where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ ({p} : Set (Two →L[ℂ] Two)) : Set (Two →L[ℂ] Two))
  centralizer_centralizer' := by
    let B := StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ ({p} : Set (Two →L[ℂ] Two)) : Set (Two →L[ℂ] Two))
    change (B : Set (Two →L[ℂ] Two)).centralizer.centralizer = ↑B
    simp only [B, StarSubalgebra.coe_centralizer_centralizer,
      Set.centralizer_centralizer_centralizer]

open scoped Pointwise in
private theorem coe_diagonal :
    (diagonal : Set (Two →L[ℂ] Two)) = ({p} : Set (Two →L[ℂ] Two)).centralizer.centralizer := by
  have hp : star p = p := by
    change ContinuousLinearMap.adjoint p = p
    simp [p]
  rw [diagonal, VonNeumannAlgebra.coe_mk, StarSubalgebra.coe_centralizer_centralizer,
    Set.star_singleton, hp, union_self]

/-- The net on `ℂ²` whose algebras are all the diagonal matrices. -/
private noncomputable def diagonalNet : CircleNet Two where
  algebras := OrderHom.const ProperArc diagonal
  locality _ a ha b hb := by
    change a ∈ (diagonal : Set (Two →L[ℂ] Two)) at ha
    change b ∈ (diagonal : Set (Two →L[ℂ] Two)) at hb
    rw [coe_diagonal] at ha hb
    exact Set.centralizer_centralizer_comm_of_comm (S := {p})
      (Set.pairwise_singleton p Commute) a ha b hb
  vacuum := e false
  vacuum_norm := by simp [e]

/-- The constant diagonal net on `ℂ²` is not spatially split. -/
example : ¬ diagonalNet.HasSpatialSplit := by
  intro h
  have hc {a b : ℝ} (hab : a < b) : closure (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) ⊆
      ((↑) : ℝ → OnePoint ℝ) '' Icc a b := by
    rw [ProperArc.coe_ofIoo]
    exact (isCompact_Icc.image OnePoint.continuous_coe).isClosed.closure_subset_iff.mpr
      (image_mono Ioo_subset_Icc_self)
  have hd : Disjoint (closure (ProperArc.ofIoo 0 1 (by norm_num) : Set (OnePoint ℝ)))
      (closure (ProperArc.ofIoo 2 3 (by norm_num) : Set (OnePoint ℝ))) := by
    refine Disjoint.mono (hc _) (hc _) (Set.disjoint_image_of_injective OnePoint.coe_injective ?_)
    exact Set.disjoint_left.mpr fun _ hx hy ↦ by linarith [hx.2, hy.1]
  have hp : p ∈ diagonal := by
    rw [← SetLike.mem_coe, coe_diagonal]
    exact Set.subset_centralizer_centralizer (mem_singleton _)
  have he (i : Bool) : e i ≠ 0 := by simp [e]
  exact shared_projection_impossible h hd hp hp (he false) (he true)
    (by simp [p, e])
    (by simp [p, e, EuclideanSpace.inner_single_left])

end CftAnyons
