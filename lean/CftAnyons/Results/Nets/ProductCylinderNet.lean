/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TensorCylinderNet
import CftAnyons.Results.Nets.ReflectedNet
import CftAnyons.Results.Nets.TensorHeat
import CftAnyons.Results.Nets.TensorImplementers
import CftAnyons.Results.Nets.TensorNetRules
import CftAnyons.Results.Nets.TensorSplit
import CftAnyons.Results.Nets.TensorTwoInterval

/-! # The net on the cylinder of two completely rational chiral nets

Two local Möbius-covariant nets give a net on the cylinder, one for each light ray. If both satisfy
the hypotheses of the uniform inverse theorem in the chiral case, then the net on the cylinder
satisfies the hypotheses of the full case. With `a_R = t - x` and `a_L = t + x` the time evolution
is the tensor product of the two evolutions, and the rotation of the time-zero circle by `x` turns
is the tensor product of the rotations by `x` and by `-x` turns.
-/

@[expose] public section

open Set

universe u

open scoped CftAnyons

namespace CftAnyons

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Two facts for the determination of the arcs -/

omit [CompleteSpace H] [CompleteSpace K] in
/-- `a ⊗ 1` and `b ⊗ 1` commute only if `a` and `b` do. -/
private theorem commute_of_map_one_right [Nontrivial K] {a b : H →L[ℂ] H}
    (h : Commute (HilbertTensor.map a (1 : K →L[ℂ] K)) (HilbertTensor.map b 1)) :
    Commute a b := by
  have e : HilbertTensor.map (a * b - b * a) (1 : K →L[ℂ] K) =
      HilbertTensor.map a 1 * HilbertTensor.map b 1 -
        HilbertTensor.map b 1 * HilbertTensor.map a 1 :=
    HilbertTensor.ext_tmul fun x y ↦ by simp
  rw [h.eq, sub_self] at e
  exact sub_eq_zero.mp ((HilbertTensor.map_eq_zero_iff.mp e).resolve_right one_ne_zero)

omit [CompleteSpace H] [CompleteSpace K] in
/-- `1 ⊗ a` and `1 ⊗ b` commute only if `a` and `b` do. -/
private theorem commute_of_map_one_left [Nontrivial H] {a b : K →L[ℂ] K}
    (h : Commute (HilbertTensor.map (1 : H →L[ℂ] H) a) (HilbertTensor.map 1 b)) :
    Commute a b := by
  have e : HilbertTensor.map (1 : H →L[ℂ] H) (a * b - b * a) =
      HilbertTensor.map 1 a * HilbertTensor.map 1 b -
        HilbertTensor.map 1 b * HilbertTensor.map 1 a :=
    HilbertTensor.ext_tmul fun x y ↦ by simp
  rw [h.eq, sub_self] at e
  exact sub_eq_zero.mp ((HilbertTensor.map_eq_zero_iff.mp e).resolve_left one_ne_zero)

/-- Every nonempty open set of points of the circle contains a proper arc. -/
private theorem exists_properArc_subset {U : Set (OnePoint ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ J : ProperArc, (J : Set (OnePoint ℝ)) ⊆ U := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective q
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp (hU.preimage continuous_circleTurnPoint) c hq
  have hδ : 0 < min ε (1 / 4) := by positivity
  have hδ' := min_le_right ε (1 / 4)
  refine ⟨.ofTurnIoo (c - min ε (1 / 4)) (c + min ε (1 / 4)) (by linarith) (by linarith), ?_⟩
  rw [ProperArc.coe_ofTurnIoo, image_subset_iff, ← Real.ball_eq_Ioo]
  exact (Metric.ball_subset_ball (min_le_left _ _)).trans hεU

/-- An arc that does not lie in `J` contains an arc disjoint from `J`. -/
private theorem exists_arc_disjoint_of_not_le {I J : ProperArc} (h : ¬ I ≤ J) :
    ∃ L : ProperArc, L ≤ I ∧ Disjoint (L : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) := by
  have hne : ((I : Set (OnePoint ℝ)) ∩ (closure (J : Set (OnePoint ℝ)))ᶜ).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, ← sdiff_eq, sdiff_eq_empty] at hc
    have h₁ := interior_maximal hc I.isOpen
    have h₂ : interior (closure (J : Set (OnePoint ℝ))) = J := by
      have := congrArg (fun L : ProperArc ↦ (L : Set (OnePoint ℝ))) J.compl_compl
      simpa only [ProperArc.coe_compl, interior_compl, _root_.compl_compl] using this
    rw [h₂] at h₁
    exact h h₁
  obtain ⟨L, hL⟩ := exists_properArc_subset (I.isOpen.inter isClosed_closure.isOpen_compl) hne
  exact ⟨L, hL.trans inter_subset_left,
    (disjoint_compl_left.mono_right subset_closure).mono_left (hL.trans inter_subset_right)⟩

/-! ### The tensor product of the nets -/

/-- The tensor product of two completely rational nets on the circle is completely rational, with
the tensor products of the rotations and of the heats. `module: product-cylinder-net.tensor` -/
theorem IsCompletelyRationalVacuumNet.tensor {A : CircleNet H} {B : CircleNet K}
    {R : ℝ → unitary (H →L[ℂ] H)} {S : ℝ → unitary (K →L[ℂ] K)}
    {T : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)} {X : H →L[ℂ] H} {Y : K →L[ℂ] K}
    (hA : IsCompletelyRationalVacuumNet A R X) (hB : IsCompletelyRationalVacuumNet B S Y)
    (hT : ∀ x, (T x : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (R x : H →L[ℂ] H) (S x)) :
    IsCompletelyRationalVacuumNet (A.tensor B) T (HilbertTensor.map X Y) where
  dynamics := hA.dynamics.tensor hB.dynamics hT
  rotation := hA.rotation.tensor hB.rotation hT
  haag := hA.haag.tensor hB.haag
  additive := hA.additive.tensor hB.additive
  implementers := by
    obtain ⟨U, hU, hU'⟩ := hA.implementers
    obtain ⟨V, hV, hV'⟩ := hB.implementers
    exact ⟨fun g ↦ ⟨HilbertTensor.map (U g : H →L[ℂ] H) (V g),
      HilbertTensor.map_mem_unitary (U g).2 (V g).2⟩, hU.tensor hV fun _ ↦ rfl,
      hU'.tensor hV' fun _ ↦ rfl⟩
  split := hA.split.tensor hB.split
  index := hA.hasFiniteTwoIntervalIndex_tensor hB

namespace LocalMobiusNet

variable (A : LocalMobiusNet H) (B : LocalMobiusNet K)

/-- Conjugation by the adjoint of `U g` maps the algebra of `g • I` into that of `I`. -/
private theorem star_conj_mem (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) {I : ProperArc}
    {T : H →L[ℂ] H} (hT : T ∈ A.algebras (g • I)) :
    star (A.U g : H →L[ℂ] H) * T * star (star (A.U g : H →L[ℂ] H)) ∈ A.algebras I := by
  have h := (A.mem_algebras_iff_conj_mem g⁻¹ _ T).mp hT
  rwa [inv_smul_smul, map_inv, show (↑(A.U g)⁻¹ : H →L[ℂ] H) = star (A.U g : H →L[ℂ] H) from
    Unitary.coe_star] at h

/-- If `φR` lifts `gR` and `φL` lifts `gL`, the operator `U_A(gL) ⊗ U_B(gR)` implements the pair
`(φR, φL)`. `module: product-cylinder-net.implements` -/
theorem tensorCylinderNet_implements {φR φL : ℝ → ℝ}
    {gR gL : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ}
    (hR : ∀ θ, Circle.exp (φR θ) = netCayley (gR • netCayley.symm (Circle.exp θ)))
    (hL : ∀ θ, Circle.exp (φL θ) = netCayley (gL • netCayley.symm (Circle.exp θ))) :
    (A.toCircleNet.tensorCylinderNet B.toCircleNet).Implements
      (HilbertTensor.map (A.U gL : H →L[ℂ] H) (B.U gR : K →L[ℂ] K)) φR φL := by
  intro O O' h
  have e₁ := DoubleCone.leftArc_image hL h
  have e₂ := DoubleCone.rightArc_image hR h
  apply Subset.antisymm
  · rintro _ ⟨T, hT, rfl⟩
    refine conj_mem_vonNeumannTensor (A.U gL) (B.U gR) (fun a ha ↦ ?_) (fun b hb ↦ ?_) hT
    · rw [e₁]
      exact (A.mem_algebras_iff_conj_mem gL _ a).mp ha
    · rw [e₂]
      exact (B.mem_algebras_iff_conj_mem gR _ b).mp hb
  · intro T hT
    have hm := conj_mem_vonNeumannTensor (M' := A.algebras O.leftArc)
      (N' := B.algebras O.rightArc) (star (A.U gL)) (star (B.U gR))
      (fun a ha ↦ A.star_conj_mem gL (e₁ ▸ ha)) (fun b hb ↦ B.star_conj_mem gR (e₂ ▸ hb)) hT
    have hs : HilbertTensor.map ((star (A.U gL) : unitary _) : H →L[ℂ] H)
        ((star (B.U gR) : unitary _) : K →L[ℂ] K) =
          star (HilbertTensor.map (A.U gL : H →L[ℂ] H) (B.U gR : K →L[ℂ] K)) :=
      (HilbertTensor.star_map _ _).symm
    rw [hs, star_star] at hm
    refine ⟨_, hm, ?_⟩
    have hW := Unitary.mul_star_self_of_mem
      (HilbertTensor.map_mem_unitary (A.U gL).2 (B.U gR).2)
    simp only [← mul_assoc, hW, one_mul]
    rw [mul_assoc, hW, mul_one]

/-- The net on the cylinder of two local Möbius-covariant nets is covariant under pairs of lifted
Möbius maps. `module: product-cylinder-net.mobius` -/
theorem tensorCylinderNet_isMobiusCovariant :
    (A.toCircleNet.tensorCylinderNet B.toCircleNet).IsMobiusCovariant := by
  rintro φR φL ⟨-, gR, hR⟩ ⟨-, gL, hL⟩
  exact ⟨⟨_, HilbertTensor.map_mem_unitary (A.U gL).2 (B.U gR).2⟩,
    A.tensorCylinderNet_implements B hR hL⟩

/-- The tensor products of the rotations by the same angle implement cylinder time.
`module: product-cylinder-net.time` -/
theorem tensorCylinderNet_isTimeCovariant :
    (A.toCircleNet.tensorCylinderNet B.toCircleNet).IsTimeCovariant fun s ↦
      HilbertTensor.map (A.U (mobiusRot s) : H →L[ℂ] H) (B.U (mobiusRot s) : K →L[ℂ] K) := by
  have h (s θ : ℝ) : Circle.exp (θ + s) =
      netCayley (mobiusRot s • netCayley.symm (Circle.exp θ)) := by
    rw [netCayley_rot_smul, Homeomorph.apply_symm_apply, Circle.exp_add, mul_comm]
  exact fun s ↦ A.tensorCylinderNet_implements B (h s) (h s)

variable {A B}

/-- If two local Möbius-covariant nets satisfy the hypotheses of the uniform inverse theorem in the
chiral case, with heats `X` and `Y`, then the net on the cylinder with the first net on the left and
the second on the right light ray satisfies the hypotheses of the full case, with the heat `X ⊗ Y`.
The rotation of the time-zero circle by `x` turns is `U_A` of the rotation by `x` turns tensor `U_B`
of the rotation by `-x` turns. `module: product-cylinder-net.hypotheses` -/
theorem tensorCylinderNet_hypotheses {X : H →L[ℂ] H} {Y : K →L[ℂ] K}
    (hA : IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X)
    (hX : ∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t)
    (hB : IsCompletelyRationalVacuumNet B.toCircleNet (fun x ↦ B.U (mobiusRot (2 * Real.pi * x))) Y)
    (hY : ∀ t : ℝ, (B.U (mobiusRot t) : K →L[ℂ] K) = stripUnitary Y t)
    {Rot : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)}
    (hRot : ∀ x : ℝ, (Rot x : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map
      (A.U (mobiusRot (2 * Real.pi * x)) : H →L[ℂ] H)
      (B.U (mobiusRot (2 * Real.pi * -x)) : K →L[ℂ] K)) :
    IsCompletelyRationalVacuumNet (A.toCircleNet.tensorCylinderNet B.toCircleNet).timeZeroNet Rot
        (HilbertTensor.map X Y) ∧
      (A.toCircleNet.tensorCylinderNet B.toCircleNet).IsMobiusCovariant ∧
      (A.toCircleNet.tensorCylinderNet B.toCircleNet).IsTimeCovariant
        (stripUnitary (HilbertTensor.map X Y)) := by
  refine ⟨?_, A.tensorCylinderNet_isMobiusCovariant B, fun s ↦ ?_⟩
  · rw [CircleNet.timeZeroNet_tensorCylinderNet]
    exact hA.tensor hB.reflect hRot
  · rw [hA.dynamics.stripUnitary_map hB.dynamics, ← hX, ← hY]
    exact A.tensorCylinderNet_isTimeCovariant B s

/-- If no arc algebra of the two nets is commutative, then the algebra of a double cone determines
its two arcs, monotonically. So neither light ray acts trivially.
`module: product-cylinder-net.arcs` -/
theorem arcs_le_of_tensorCylinderNet_algebras_le
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b)
    (hB : ∀ I : ProperArc, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b)
    {O O' : DoubleCone} (h : (A.toCircleNet.tensorCylinderNet B.toCircleNet).algebras O ≤
      (A.toCircleNet.tensorCylinderNet B.toCircleNet).algebras O') :
    O.leftArc ≤ O'.leftArc ∧ O.rightArc ≤ O'.rightArc := by
  have : Nontrivial H := ⟨A.vacuum, 0, fun e ↦ by simpa [e] using A.vacuum_norm⟩
  have : Nontrivial K := ⟨B.vacuum, 0, fun e ↦ by simpa [e] using B.vacuum_norm⟩
  constructor <;> by_contra hn <;> obtain ⟨L, hL, hd⟩ := exists_arc_disjoint_of_not_le hn
  · obtain ⟨a, ha, b, hb, hab⟩ := hA L
    refine hab (commute_of_map_one_right (K := K) ?_)
    have hm := h (map_one_right_mem_vonNeumannTensor (B.algebras O.rightArc)
      (A.algebras.monotone hL ha))
    refine (mem_vonNeumannTensor_iff.mp hm (HilbertTensor.map b 1) (fun c hc ↦ ?_)
      fun c _ ↦ HilbertTensor.ext_tmul fun x y ↦ by simp).symm
    have hcb := (A.locality hd b hb c hc).symm.eq
    exact HilbertTensor.ext_tmul fun x y ↦ by
      simpa using congrArg (HilbertTensor.tmul · y) (DFunLike.congr_fun hcb x)
  · obtain ⟨a, ha, b, hb, hab⟩ := hB L
    refine hab (commute_of_map_one_left (H := H) ?_)
    have hm := h (map_one_left_mem_vonNeumannTensor (A.algebras O.leftArc)
      (B.algebras.monotone hL ha))
    refine (mem_vonNeumannTensor_iff.mp hm (HilbertTensor.map 1 b)
      (fun c _ ↦ HilbertTensor.ext_tmul fun x y ↦ by simp) fun c hc ↦ ?_).symm
    have hcb := (B.locality hd b hb c hc).symm.eq
    exact HilbertTensor.ext_tmul fun x y ↦ by
      simpa using congrArg (HilbertTensor.tmul x ·) (DFunLike.congr_fun hcb y)

end LocalMobiusNet

end CftAnyons
