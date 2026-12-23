import CftAnyons.Defs.DiffeomorphismCovariantNet
import CftAnyons.Defs.ChiralCylinderNet
import CftAnyons.Defs.TensorCylinderNet
import CftAnyons.Defs.UpperExtension
import CftAnyons.Defs.StripUnitary
import CftAnyons.Defs.ExtendedTraceNorm
import CftAnyons.Results.Nets.PositiveTranslations
import CftAnyons.Results.Nets.MobiusLift

open Set
open scoped ContDiff
namespace CftAnyons
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def liftedMobiusGroup : Subgroup (ℝ ≃ₜ ℝ) where
  carrier := {φ | IsLiftedMobius φ}
  one_mem' := isLiftedMobius_id
  mul_mem' := by
    rintro f g ⟨hf, a, ha⟩ ⟨hg, b, hb⟩
    refine ⟨hf.comp hg, a * b, fun θ ↦ ?_⟩
    change Circle.exp (f (g θ)) = _
    rw [ha, hb, Homeomorph.symm_apply_apply, mul_smul]
  inv_mem' := by
    rintro f ⟨hf, a, ha⟩
    refine ⟨f.symm.continuous, a⁻¹, fun θ ↦ ?_⟩
    change Circle.exp (f.symm θ) = _
    have h := ha (f.symm θ)
    rw [f.apply_symm_apply] at h
    rw [h, Homeomorph.symm_apply_apply, inv_smul_smul, Homeomorph.apply_symm_apply]

instance : TopologicalSpace liftedMobiusGroup :=
  .induced (fun φ ↦ (⟨φ.val, φ.val.continuous⟩ : C(ℝ, ℝ))) inferInstance

def liftedShift (s : ℝ) : liftedMobiusGroup := ⟨Homeomorph.addRight s, (isLiftedMobius_add s).1⟩

theorem exists_liftedTranslate (a : ℝ) : ∃ φ : liftedMobiusGroup, φ.val Real.pi = Real.pi ∧
    ∀ θ, Circle.exp (φ.val θ) = netCayley (mobiusTranslate a • netCayley.symm (Circle.exp θ)) := sorry
noncomputable def liftedTranslate (a : ℝ) : liftedMobiusGroup := (exists_liftedTranslate a).choose

structure MobiusCylinderNet (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] extends CylinderNet H where
  U : liftedMobiusGroup × liftedMobiusGroup →* unitary (H →L[ℂ] H)
  stronglyContinuous : ∀ ξ : H, Continuous fun g ↦ (U g : H →L[ℂ] H) ξ
  covariance : ∀ g, toCylinderNet.Implements (U g) g.1.val g.2.val
  deck : U (liftedShift (-(2 * Real.pi)), liftedShift (2 * Real.pi)) = 1
  positiveEnergy : HasUpperExtension fun a ↦ (U (liftedTranslate a, liftedTranslate a) : H →L[ℂ] H)
  vacuum_invariant : ∀ g, (U g : H →L[ℂ] H) vacuum = vacuum
  vacuum_cyclic : Dense ((fun T : H →L[ℂ] H ↦ T vacuum) ''
    Set.centralizer (Set.centralizer (⋃ O : DoubleCone, (algebras O : Set (H →L[ℂ] H)))))

/-- The projection of the group of lifts, as data: existence is on paper. -/
structure Proj where
  p : liftedMobiusGroup →* PSL
  cont : Continuous p
  lift : ∀ (φ : liftedMobiusGroup) θ, Circle.exp (φ.val θ) =
    netCayley (p φ • netCayley.symm (Circle.exp θ))
  faithful : ∀ g h : PSL, (∀ x : OnePoint ℝ, g • x = h • x) → g = h

theorem Proj.eq (P : Proj) (φ : liftedMobiusGroup) (g : PSL)
    (h : ∀ θ, Circle.exp (φ.val θ) = netCayley (g • netCayley.symm (Circle.exp θ))) : P.p φ = g := by
  refine P.faithful _ _ fun x ↦ ?_
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (netCayley x)
  have := (P.lift φ θ).symm.trans (h θ)
  rw [hθ, netCayley.symm_apply_apply] at this
  exact netCayley.injective this

theorem Proj.shift (P : Proj) (s : ℝ) : P.p (liftedShift s) = mobiusRot s :=
  P.eq _ _ (isLiftedMobius_add s).2

/-- A chiral net on the left ray, with trivial right part, is a net in the sense of the plan. -/
noncomputable def chiral (P : Proj) (A : LocalMobiusNet H) : MobiusCylinderNet H where
  toCylinderNet := A.toCircleNet.toCylinderNet
  U := A.U.comp (P.p.comp (MonoidHom.snd _ _))
  stronglyContinuous ξ := (A.stronglyContinuous ξ).comp (P.cont.comp continuous_snd)
  covariance g := A.toCylinderNet_implements (P.lift g.2)
  deck := by
    change A.U (P.p (liftedShift (2 * Real.pi))) = 1
    rw [P.shift, mobiusRot_two_pi, map_one]
  positiveEnergy := by
    have h := hasUpperExtension_mobiusTranslate A.stronglyContinuous A.positiveEnergy
    convert h using 3 with a
    exact congrArg A.U (P.eq _ _ (exists_liftedTranslate a).choose_spec.2)
  vacuum_invariant g := A.vacuum_invariant _
  vacuum_cyclic := A.vacuum_cyclic.mono <| image_mono <| centralizer_subset <| centralizer_subset <|
    iUnion_subset fun I ↦ by
      refine subset_trans ?_ (subset_iUnion _ I.timeZeroCone)
      change _ ⊆ (A.algebras I.timeZeroCone.leftArc : Set (H →L[ℂ] H))
      rw [DoubleCone.leftArc_timeZeroCone]

/-- Same for the right ray. -/
noncomputable def rightNet (A : LocalMobiusNet H) : CylinderNet H where
  algebras := ⟨fun O ↦ A.algebras O.rightArc, A.algebras.monotone.comp DoubleCone.rightArc_mono⟩
  locality h := A.locality (DoubleCone.rightArc_disjoint h)
  vacuum := A.vacuum
  vacuum_norm := A.vacuum_norm

theorem right_covariance (P : Proj) (A : LocalMobiusNet H) (g : liftedMobiusGroup × liftedMobiusGroup) :
    (rightNet A).Implements (A.U (P.p g.1) : H →L[ℂ] H) g.1.val g.2.val := by
  intro O O' h
  have hc := A.covariance (P.p g.1) O.rightArc
  rw [map_inv, show (↑(A.U (P.p g.1))⁻¹ : H →L[ℂ] H) = star (A.U (P.p g.1) : H →L[ℂ] H) from
    Unitary.coe_star, ← DoubleCone.rightArc_image (P.lift g.1) h] at hc
  exact hc

/-- The heat of the chiral net is the heat of the definition. -/
theorem chiral_heat (P : Proj) (A : LocalMobiusNet H) (X : H →L[ℂ] H)
    (hX : ∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) (s : ℝ) :
    ((chiral P A).U (liftedShift s, liftedShift s) : H →L[ℂ] H) = stripUnitary X s := by
  change (A.U (P.p (liftedShift s)) : H →L[ℂ] H) = _
  rw [P.shift, hX]

/-- The wedge of the plan: `a_R < 0 < a_L`. -/
theorem wedge_mem {aR aL : ℝ} (hR : -Real.pi < aR ∧ aR < 0) (hL : 0 < aL ∧ aL < Real.pi) :
    (aR, aL) ∈ (ProperArc.ofTurnIoo 0 (1/2) (by norm_num) (by norm_num)).timeZeroCone := by
  rw [← SetLike.mem_coe, ProperArc.coe_timeZeroCone_ofTurnIoo]
  refine mem_iUnion.mpr ⟨0, (aR, aL), ⟨⟨?_, ?_⟩, ?_, ?_⟩, by simp⟩ <;> simp <;> linarith [hR.1, hR.2, hL.1, hL.2]

def liftedDiffeoGroup : Subgroup (ℝ ≃ₜ ℝ) where
  carrier := {f | StrictMono f ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
    ∀ θ, f (θ + 2 * Real.pi) = f θ + 2 * Real.pi}
  one_mem' := ⟨strictMono_id, contDiff_id, contDiff_id, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro f g ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    refine ⟨h1.comp k1, h2.comp k2, k3.comp h3, fun θ ↦ ?_⟩
    change f (g _) = f (g _) + _
    rw [k4, h4]
  inv_mem' := by
    rintro f ⟨h1, h2, h3, h4⟩
    refine ⟨fun a b hab ↦ ?_, h3, h2, fun θ ↦ ?_⟩
    · change f.symm a < f.symm b
      rw [← h1.lt_iff_lt]; simpa using hab
    · change f.symm _ = f.symm _ + _
      rw [f.symm_apply_eq, h4, f.apply_symm_apply]

namespace MobiusCylinderNet
def IsDiffeomorphismCovariant (A : MobiusCylinderNet H) : Prop :=
  ∃ V : liftedDiffeoGroup × liftedDiffeoGroup → unitary (H →L[ℂ] H),
    (∀ g, A.Implements (V g) g.1.val g.2.val) ∧
    (∀ g h, ∃ z : ℂ, ‖z‖ = 1 ∧ (V g : H →L[ℂ] H) * V h = z • (V (g * h) : H →L[ℂ] H)) ∧
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)) (F G : (Fin n → ℝ) → ℝ → ℝ)
        (h : S → liftedDiffeoGroup × liftedDiffeoGroup),
      (∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t) ∧
        ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ G p.1 p.2) (s, t)) →
      (∀ (s : S) (t : ℝ), (h s).1.val t = F s t ∧ (h s).2.val t = G s t) →
      ∀ ξ η : H, Continuous fun s : S ↦ ‖inner ℂ η ((V (h s) : H →L[ℂ] H) ξ)‖) ∧
    (∀ (g : liftedDiffeoGroup × liftedDiffeoGroup) (O : DoubleCone),
      (∀ x ∈ (O : Set (ℝ × ℝ)), (g.1.val x.1, g.2.val x.2) = x) →
      (V g : H →L[ℂ] H) ∈ (A.algebras O).commutant) ∧
    ∀ m : liftedMobiusGroup × liftedMobiusGroup, ∃ g : liftedDiffeoGroup × liftedDiffeoGroup,
      g.1.val = m.1.val ∧ g.2.val = m.2.val ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (V g : H →L[ℂ] H) = z • (A.U m : H →L[ℂ] H)
end MobiusCylinderNet

/-- The projection from lifts to diffeomorphisms, as data. -/
structure DProj where
  q : liftedDiffeoGroup →* circleDiffeoGroup
  lift : ∀ f θ, (q f).val (netCayley.symm (Circle.exp θ)) = netCayley.symm (Circle.exp (f.val θ))
  smooth : ∀ m : liftedMobiusGroup, m.val ∈ liftedDiffeoGroup

theorem chiral_diffeo (P : Proj) (Q : DProj) (A : LocalMobiusNet H)
    (hA : A.IsDiffeomorphismCovariant) : (chiral P A).IsDiffeomorphismCovariant := by
  obtain ⟨U, hU, hc, hf, hm⟩ := hA
  refine ⟨fun g ↦ U (Q.q g.2), fun g O O' h ↦ ?_, fun g h ↦ ?_, fun n S F G h hs hl ξ η ↦ ?_,
    fun g O h ↦ ?_, fun m ↦ ?_⟩
  · have := hU.covariant (Q.q g.2) O.leftArc
    refine this.trans ?_
    change (A.algebras _ : Set (H →L[ℂ] H)) = A.algebras O'.leftArc
    congr 2
    apply ProperArc.ext
    rw [ProperArc.coe_map, DoubleCone.coe_leftArc, DoubleCone.coe_leftArc, h, image_image, image_image]
    exact image_congr fun x _ ↦ Q.lift g.2 x.2
  · obtain ⟨z, hz, h'⟩ := hU.projective_mul (Q.q g.2) (Q.q h.2)
    exact ⟨z, hz, by rw [h', ← map_mul]; rfl⟩
  · have hpi : (2 * Real.pi) ≠ 0 := by positivity
    refine hc n S (fun s t ↦ G s (2 * Real.pi * t) / (2 * Real.pi)) (fun s ↦ Q.q (h s).2)
      (fun s hs' t ↦ ?_) (fun s t ↦ ?_) ξ η
    · have h1 := (hs s hs' (2 * Real.pi * t)).2
      have h2 : ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ (p.1, 2 * Real.pi * p.2)) (s, t) := by
        fun_prop
      exact (ContDiffAt.comp (s, t) h1 h2).div_const _
    · rw [circleTurnPoint, circleTurnPoint, Q.lift, (hl s _).2, mul_div_cancel₀ _ hpi]
  · refine hf (Q.q g.2) O.leftArc ?_
    rintro p ⟨x, hx, rfl⟩
    change (Q.q g.2).val (netCayley.symm (Circle.exp x.2)) = _
    rw [Q.lift, show g.2.val x.2 = x.2 from congrArg Prod.snd (h x hx)]
  · refine ⟨(⟨m.1.val, Q.smooth _⟩, ⟨m.2.val, Q.smooth _⟩), rfl, rfl, ?_⟩
    obtain ⟨g, hg, z, hz, he⟩ := hm (P.p m.2)
    refine ⟨z, hz, ?_⟩
    have : Q.q ⟨m.2.val, Q.smooth _⟩ = g := by
      apply Subtype.ext
      ext1 x
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective (netCayley x)
      obtain rfl : netCayley.symm (Circle.exp θ) = x := by rw [hθ, netCayley.symm_apply_apply]
      rw [Q.lift, hg]
      apply netCayley.injective
      rw [Homeomorph.apply_symm_apply]
      exact P.lift m.2 θ
    change (U (Q.q ⟨m.2.val, _⟩) : H →L[ℂ] H) = _
    rw [this, he]; rfl
end CftAnyons
