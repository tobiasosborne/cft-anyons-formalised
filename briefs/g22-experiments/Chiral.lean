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
end CftAnyons
