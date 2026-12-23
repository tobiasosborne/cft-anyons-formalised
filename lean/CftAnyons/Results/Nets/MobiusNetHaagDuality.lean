/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.Results.Nets.CommutantFromRealVectors
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.StandardNetDuality

/-!
# Haag duality of local Möbius covariant nets

The vacuum need not be unique, and strong additivity or the split property are not used.

For an arc `I` let `K I` be the closure of the vectors `x Ω` with `x` self-adjoint in `A(I)`. By
locality and the Reeh–Schlieder property the `K I` are standard subspaces, and they form an isotone,
local and covariant family. So the subspace of the complementary arc is the symplectic complement of
`K I`. It contains `x Ω` for every self-adjoint `x` in the commutant of `A(I)`, and by the criterion
of real vectors the commutant is the algebra of the complementary arc.
-/

@[expose] public section

namespace CftAnyons

open ClosedSubmodule ComplexStarModule
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vectors `x Ω` with `x` self-adjoint in `M`. -/
private def realOrbit (M : VonNeumannAlgebra H) (Ω : H) : Set H :=
  (fun T : H →L[ℂ] H ↦ T Ω) '' {x | x ∈ M ∧ IsSelfAdjoint x}

/-- The closed real span of the vectors `x Ω` with `x` self-adjoint in `M`. -/
private noncomputable def realVectors (M : VonNeumannAlgebra H) (Ω : H) : ClosedSubmodule ℝ H :=
  (Submodule.span ℝ (realOrbit M Ω)).closure

private lemma apply_mem_realVectors {M : VonNeumannAlgebra H} {Ω : H} {x : H →L[ℂ] H} (hx : x ∈ M)
    (hsa : IsSelfAdjoint x) : x Ω ∈ realVectors M Ω :=
  subset_closure (Submodule.subset_span ⟨x, ⟨hx, hsa⟩, rfl⟩)

/-- To contain the real vectors of `M` it suffices to contain each `x Ω`. -/
private lemma realVectors_le {M : VonNeumannAlgebra H} {Ω : H} {S : ClosedSubmodule ℝ H}
    (h : ∀ x ∈ M, IsSelfAdjoint x → x Ω ∈ S) : realVectors M Ω ≤ S := by
  refine Submodule.closure_le.mpr (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, ⟨hx, hsa⟩, rfl⟩
  exact h x hx hsa

/-- The vectors `x Ω` already form a real subspace, so the span is not needed. -/
private lemma coe_realVectors (M : VonNeumannAlgebra H) (Ω : H) :
    (realVectors M Ω : Set H) = closure (realOrbit M Ω) := by
  let S : Submodule ℝ H :=
    { carrier := realOrbit M Ω
      zero_mem' := ⟨0, ⟨zero_mem M, .zero _⟩, rfl⟩
      add_mem' := by
        rintro _ _ ⟨x, ⟨hx, hx'⟩, rfl⟩ ⟨y, ⟨hy, hy'⟩, rfl⟩
        exact ⟨x + y, ⟨add_mem hx hy, hx'.add hy'⟩, rfl⟩
      smul_mem' := by
        rintro r _ ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨r • x,
          ⟨M.toStarSubalgebra.smul_mem hx (r : ℂ), (IsSelfAdjoint.all r).smul hx'⟩, rfl⟩ }
  change closure (Submodule.span ℝ (S : Set H) : Set H) = closure (S : Set H)
  rw [Submodule.span_eq]

/-- If `Ω` is cyclic for `M`, the real vectors of `M` span a dense complex subspace. -/
private lemma realVectors_sup_mulI {M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M : Set (H →L[ℂ] H)))) :
    realVectors M Ω ⊔ (realVectors M Ω).mulI = ⊤ := by
  set S := realVectors M Ω ⊔ (realVectors M Ω).mulI
  refine top_le_iff.mp fun v _ ↦ closure_minimal ?_ S.isClosed (hΩ v)
  rintro _ ⟨x, hx, rfl⟩
  have hx' : star x ∈ M := star_mem hx
  have hre : (ℜ x : H →L[ℂ] H) ∈ M := by
    rw [realPart_apply_coe]
    exact M.toStarSubalgebra.smul_mem (add_mem hx hx') ((2⁻¹ : ℝ) : ℂ)
  have him : (ℑ x : H →L[ℂ] H) ∈ M := by
    rw [imaginaryPart_apply_coe]
    exact M.toStarSubalgebra.smul_mem
      (M.toStarSubalgebra.smul_mem (sub_mem hx hx') ((2⁻¹ : ℝ) : ℂ)) (-Complex.I)
  have h₁ : (ℜ x : H →L[ℂ] H) Ω ∈ S :=
    (le_sup_left : _ ≤ S) (apply_mem_realVectors hre (ℜ x).2)
  have h₂ : Complex.I • (ℑ x : H →L[ℂ] H) Ω ∈ S := by
    refine (le_sup_right : _ ≤ S) (mem_mulI_iff'.mpr ?_)
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    exact apply_mem_realVectors him (ℑ x).2
  have h : x Ω = (ℜ x : H →L[ℂ] H) Ω + Complex.I • (ℑ x : H →L[ℂ] H) Ω :=
    congr($((realPart_add_I_smul_imaginaryPart x).symm) Ω)
  change x Ω ∈ S
  rw [h]
  exact add_mem h₁ h₂

/-- Self-adjoint elements of the commutant give vectors in the symplectic complement. -/
private lemma apply_mem_symplComp {M : VonNeumannAlgebra H} (Ω : H) {y : H →L[ℂ] H}
    (hy : y ∈ M.commutant) (hsa : IsSelfAdjoint y) : y Ω ∈ (realVectors M Ω).symplComp := by
  refine mem_symplComp_closure_span_iff.mpr ?_
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  have hxy : x (y Ω) = y (x Ω) := congr($(VonNeumannAlgebra.mem_commutant_iff.mp hy x hx) Ω)
  have h : ⟪x Ω, y Ω⟫_ℂ = ⟪y Ω, x Ω⟫_ℂ := calc
    _ = ⟪Ω, x (y Ω)⟫_ℂ := hx'.isSymmetric _ _
    _ = ⟪y Ω, x Ω⟫_ℂ := by rw [hxy]; exact (hsa.isSymmetric _ _).symm
  exact Complex.conj_eq_iff_im.mp ((inner_conj_symm _ _).trans h.symm)

private lemma realVectors_le_symplComp {M N : VonNeumannAlgebra H} (Ω : H) (h : N ≤ M.commutant) :
    realVectors N Ω ≤ (realVectors M Ω).symplComp :=
  realVectors_le fun _ hy ↦ apply_mem_symplComp Ω (h hy)

/-- If `Ω` is cyclic for an algebra that commutes with `M`, the real vectors `K` of `M` satisfy
`K ⊓ i K = ⊥`. -/
private lemma realVectors_inf_mulI {M N : VonNeumannAlgebra H} {Ω : H} (h : M ≤ N.commutant)
    (hN : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (N : Set (H →L[ℂ] H)))) :
    realVectors M Ω ⊓ (realVectors M Ω).mulI = ⊥ := by
  have hK := realVectors_le_symplComp Ω h
  have hI : (realVectors M Ω).mulI ≤ (realVectors N Ω).mulI.symplComp := by
    rw [← mulI_symplComp]
    exact fun v hv ↦ mem_mulI_iff'.mpr (hK (mem_mulI_iff'.mp hv))
  refine le_bot_iff.mp ((inf_le_inf hK hI).trans ?_)
  rw [← symplComp_sup, realVectors_sup_mulI hN, ← mulI_orthogonal_eq_symplComp]
  simp

namespace LocalMobiusNet

/-- The standard subspace of an arc. -/
private noncomputable def arcSubspace (A : LocalMobiusNet H) (I : ProperArc) :
    StandardSubspace H where
  toClosedSubmodule := realVectors (A.algebras I) A.vacuum
  IsSeparating :=
    realVectors_inf_mulI (A.le_commutant_compl I) (A.hasCyclicSeparatingVacuum I.compl).1
  IsCyclic := realVectors_sup_mulI (A.hasCyclicSeparatingVacuum I).1

private lemma compl_le_commutant (A : LocalMobiusNet H) (I : ProperArc) :
    A.algebras I.compl ≤ (A.algebras I).commutant := by
  simpa only [ProperArc.compl_compl] using A.le_commutant_compl I.compl

private lemma arcSubspace_covariant (A : LocalMobiusNet H)
    (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) (I : ProperArc) {v : H}
    (hv : v ∈ (A.arcSubspace I).toClosedSubmodule) :
    (A.U g : H →L[ℂ] H) v ∈ (A.arcSubspace (g • I)).toClosedSubmodule := by
  let u : H →L[ℂ] H := A.U g
  have hv' : v ∈ closure (realOrbit (A.algebras I) A.vacuum) := by
    rw [← coe_realVectors]; exact hv
  refine closure_minimal (t := u ⁻¹' (A.arcSubspace (g • I)).toClosedSubmodule) ?_
    ((A.arcSubspace (g • I)).toClosedSubmodule.isClosed.preimage u.continuous) hv'
  rintro _ ⟨x, ⟨hx, hsa⟩, rfl⟩
  have hu : star u * u = 1 := Unitary.coe_star_mul_self (A.U g)
  have hΩ : star u A.vacuum = A.vacuum := by
    have h : star u (u A.vacuum) = A.vacuum := congr($hu A.vacuum)
    rwa [show u A.vacuum = A.vacuum from A.vacuum_invariant g] at h
  have h := apply_mem_realVectors (Ω := A.vacuum) ((A.mem_algebras_iff_conj_mem g I x).mp hx)
    (hsa.conjugate u)
  change u (x (star u A.vacuum)) ∈ _ at h
  rw [hΩ] at h
  exact h

private lemma arcSubspace_compl (A : LocalMobiusNet H) (I : ProperArc) :
    A.arcSubspace I.compl = (A.arcSubspace I).symplComp :=
  standardSubspace_compl_eq_symplComp A.stronglyContinuous A.positiveEnergy
    (fun _ _ hIJ ↦ realVectors_le fun _ hx ↦ apply_mem_realVectors (A.algebras.monotone hIJ hx))
    (fun g I _ ↦ A.arcSubspace_covariant g I)
    (fun I ↦ realVectors_le_symplComp A.vacuum (A.compl_le_commutant I)) I

end LocalMobiusNet

/-- **Haag duality on the circle.** In every local Möbius covariant net with positive energy and
cyclic vacuum the algebra of the complementary arc is the commutant of the algebra of the arc.
`module: mobius-net-haag-duality.main` -/
theorem LocalMobiusNet.isHaagDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : LocalMobiusNet H) : A.toCircleNet.IsHaagDual := by
  intro I
  refine VonNeumannAlgebra.eq_of_forall_apply_mem_closure (Ω := A.vacuum)
    (A.compl_le_commutant I) ?_ fun x hx hsa ↦ ?_
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact (A.hasCyclicSeparatingVacuum I).1
  · have h : x A.vacuum ∈ (A.arcSubspace I.compl).toClosedSubmodule := by
      rw [A.arcSubspace_compl]
      exact apply_mem_symplComp A.vacuum hx hsa
    change x A.vacuum ∈ (realVectors (A.algebras I.compl) A.vacuum : Set H) at h
    rwa [coe_realVectors] at h

end CftAnyons
