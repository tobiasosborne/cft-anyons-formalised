/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OperatorAmplification

/-! # Strong density in the bicommutant -/

@[expose] public section

open scoped InnerProductSpace
open ContinuousLinearMap

namespace CftAnyons.StarSubalgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

private noncomputable def diagonal (B : H →L[ℂ] H) :
    PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)
  e.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.piMap fun _ ↦ B).comp
    e.toContinuousLinearMap)

private theorem diagonal_adjoint [Fintype ι] (B : H →L[ℂ] H) :
    (diagonal (ι := ι) B).adjoint = diagonal B.adjoint := by
  ext1 x
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (adjoint_inner_right B _ _).symm

private noncomputable def orbit (u : PiLp 2 (fun _ : ι ↦ H)) :
    (H →L[ℂ] H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℂ H (u i))

private theorem commute_diagonal_of_mem_centralizer [Finite ι]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))))
    (P : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H))
    (hP : ∀ b ∈ A, ∀ u, P (diagonal b u) = diagonal b (P u))
    (u : PiLp 2 (fun _ : ι ↦ H)) :
    P (diagonal T u) = diagonal T (P u) := by
  classical
  let := Fintype.ofFinite ι
  let K := PiLp 2 (fun _ : ι ↦ H)
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)
  let J (j : ι) : H →L[ℂ] K := e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : ι ↦ H) j)
  have diagonal_single (B : H →L[ℂ] H) (j : ι) (x : H) :
      diagonal B (J j x) = J j (B x) := by
    apply PiLp.ext
    intro i
    change B (PiLp.single 2 (β := fun _ : ι ↦ H) j x i) =
      PiLp.single 2 (β := fun _ : ι ↦ H) j (B x) i
    by_cases hij : i = j <;> simp [hij, PiLp.single_apply]
  let entry (i j : ι) : H →L[ℂ] H := (PiLp.proj 2 (fun _ : ι ↦ H) i).comp (P.comp (J j))
  have hentry (i j : ι) : entry i j ∈ Set.centralizer (A : Set (H →L[ℂ] H)) := by
    intro b hb
    ext x
    have h := congrArg (fun z : K ↦ z i) (hP b hb (J j x))
    rw [diagonal_single] at h
    exact h.symm
  have sum_entries (v : K) (i : ι) : (P v) i = ∑ j, entry i j (v j) :=
    (sum_comp_single ℂ (fun _ : ι ↦ H) ((PiLp.proj 2 (fun _ : ι ↦ H) i).comp
      (P.comp e.symm.toContinuousLinearMap)) (e v)).symm
  apply PiLp.ext
  intro i
  change (P (diagonal T u)) i = T ((P u) i)
  rw [sum_entries, sum_entries, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ DFunLike.congr_fun (hT _ (hentry i j)) (u j)

private theorem orbit_mem_closure [Finite ι] (A : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))))
    (u : PiLp 2 (fun _ : ι ↦ H)) :
    orbit u T ∈ closure (Set.range fun b : A ↦ orbit u (b : H →L[ℂ] H)) := by
  let := Fintype.ofFinite ι
  let K := PiLp 2 (fun _ : ι ↦ H)
  let f : A →ₗ[ℂ] K := (orbit u).toLinearMap.comp A.subtype.toLinearMap
  let W := (LinearMap.range f).topologicalClosure
  let : CompleteSpace W := (LinearMap.range f).isClosed_topologicalClosure.completeSpace_coe
  have hu : u ∈ W := (LinearMap.range f).le_topologicalClosure ⟨1, by
    apply PiLp.ext
    intro i
    exact one_apply_eq_self (F := H →L[ℂ] H) (u i)⟩
  have hinv (b : A) : Set.MapsTo (diagonal (ι := ι) (b : H →L[ℂ] H))
      (LinearMap.range f : Set K) (LinearMap.range f : Set K) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨b * a, rfl⟩
  have hcomm (b : H →L[ℂ] H) (hb : b ∈ A) (v : K) :
      W.starProjection (diagonal b v) = diagonal b (W.starProjection v) := by
    apply W.starProjection_commutes_of_invariant
    · exact (hinv ⟨b, hb⟩).closure (diagonal (ι := ι) b).continuous
    · rw [diagonal_adjoint]
      exact (hinv ⟨star b, star_mem hb⟩).closure (diagonal (ι := ι) b.adjoint).continuous
  have h := commute_diagonal_of_mem_centralizer A T hT W.starProjection hcomm u
  rw [W.starProjection_eq_self_iff.mpr hu] at h
  exact W.starProjection_eq_self_iff.mp h

/-- An operator in the double centralizer of a unital star subalgebra can be approximated
on any finite family of vectors by an element of the subalgebra. `module: strong-density.dense` -/
theorem exists_forall_norm_sub_lt_of_mem_centralizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))))
    {n : ℕ} (ξ : Fin n → H) {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ A, ∀ i, ‖T (ξ i) - a (ξ i)‖ < ε := by
  let u := WithLp.toLp 2 ξ
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (orbit_mem_closure A T hT u) ε hε
  rw [dist_eq_norm] at ha
  exact ⟨a, a.property, fun i ↦ (PiLp.norm_apply_le (orbit u T - orbit u a) i).trans_lt ha⟩

private theorem selfAdjoint_orbit_mem_closure [Finite ι]
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))))
    (u : PiLp 2 (fun _ : ι ↦ H)) (hsa : IsSelfAdjoint T) :
    orbit u T ∈ closure (Set.range fun b : {b : H →L[ℂ] H // b ∈ A ∧ IsSelfAdjoint b} ↦
      orbit u (b : H →L[ℂ] H)) := by
  let := Fintype.ofFinite ι
  let K := PiLp 2 (fun _ : ι ↦ H)
  let : InnerProductSpace ℝ K := InnerProductSpace.complexToReal
  let S : Submodule ℝ (H →L[ℂ] H) :=
    A.toSubalgebra.toSubmodule.restrictScalars ℝ ⊓ selfAdjoint.submodule ℝ (H →L[ℂ] H)
  let f : S →ₗ[ℝ] K := ((orbit u).toLinearMap.restrictScalars ℝ).comp S.subtype
  change orbit u T ∈ (LinearMap.range f).topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
  intro η hη
  rw [real_inner_comm]
  change (⟪η, orbit u T⟫_ℂ).re = 0
  -- The pairing with the symmetrized orbit is a continuous pairing on the enlarged tuple.
  let w : PiLp 2 (fun _ : ι ⊕ ι ↦ H) := WithLp.toLp 2 (Sum.elim u.ofLp η.ofLp)
  let v : PiLp 2 (fun _ : ι ⊕ ι ↦ H) := WithLp.toLp 2 (Sum.elim η.ofLp u.ofLp)
  let φ (x : PiLp 2 (fun _ : ι ⊕ ι ↦ H)) : ℝ := (⟪v, x⟫_ℂ).re
  have hpair (B : H →L[ℂ] H) : φ (orbit w B) = (⟪η, orbit u (B + star B)⟫_ℂ).re := by
    change (⟪v, orbit w B⟫_ℂ).re = _
    rw [PiLp.inner_apply, Fintype.sum_sum_type, map_add, inner_add_right, Complex.add_re,
      Complex.add_re]
    congr 1
    rw [PiLp.inner_apply]
    simp only [← Complex.reCLM_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (⟪u i, B (η i)⟫_ℂ).re = (⟪η i, B.adjoint (u i)⟫_ℂ).re
    rw [adjoint_inner_right]
    exact inner_re_symm (𝕜 := ℂ) (u i) (B (η i))
  have hzero : Set.MapsTo φ (Set.range fun b : A ↦ orbit w (b : H →L[ℂ] H)) ({0} : Set ℝ) := by
    rintro _ ⟨b, rfl⟩
    rw [Set.mem_singleton_iff, hpair]
    have hb : (b : H →L[ℂ] H) + star (b : H →L[ℂ] H) ∈ A :=
      add_mem b.property (star_mem b.property)
    let c : S := ⟨(b : H →L[ℂ] H) + star (b : H →L[ℂ] H),
      hb, by
        change IsSelfAdjoint ((b : H →L[ℂ] H) + star (b : H →L[ℂ] H))
        simp [isSelfAdjoint_iff, add_comm]⟩
    exact (Submodule.mem_orthogonal' _ _).mp hη _ (LinearMap.mem_range_self f c)
  have hφ : Continuous φ := Complex.continuous_re.comp (continuous_const.inner continuous_id)
  have h := Set.mem_singleton_iff.mp
    (hzero.closure_left hφ isClosed_singleton (orbit_mem_closure A T hT w))
  rw [hpair, hsa.star_eq, map_add, inner_add_right, Complex.add_re] at h
  linarith

/-- A self-adjoint operator in the double centralizer admits self-adjoint approximants from the
subalgebra on any finite family of vectors. `module: strong-density.selfadjoint` -/
theorem exists_isSelfAdjoint_forall_norm_sub_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T ∈ Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))))
    {n : ℕ} (ξ : Fin n → H) {ε : ℝ} (hε : 0 < ε) (hsa : IsSelfAdjoint T) :
    ∃ a ∈ A, IsSelfAdjoint a ∧ ∀ i, ‖T (ξ i) - a (ξ i)‖ < ε := by
  let u := WithLp.toLp 2 ξ
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
    Metric.mem_closure_iff.mp (selfAdjoint_orbit_mem_closure A T hT u hsa) ε hε
  rw [dist_eq_norm] at ha
  exact ⟨a, a.property.1, a.property.2,
    fun i ↦ (PiLp.norm_apply_le (orbit u T - orbit u a) i).trans_lt ha⟩

end CftAnyons.StarSubalgebra
