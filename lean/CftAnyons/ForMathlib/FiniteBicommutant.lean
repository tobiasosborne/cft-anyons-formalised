/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OperatorAmplification
public import CftAnyons.ForMathlib.PiLpBlocks

/-! # The finite-dimensional bicommutant theorem -/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons.StarSubalgebra

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

private theorem exists_apply_eq_of_mem_bicommutant (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {X : K →L[ℂ] K} (hX : X ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))))
    (v : K) : ∃ A ∈ M, A v = X v := by
  let f : M →ₗ[ℂ] K := (ContinuousLinearMap.apply ℂ K v).toLinearMap.comp M.subtype.toLinearMap
  let W := LinearMap.range f
  have hv : v ∈ W := ⟨1, rfl⟩
  have hinv (B : M) (x : K) (hx : x ∈ W) : B.val x ∈ W := by
    obtain ⟨A, rfl⟩ := hx
    exact ⟨B * A, rfl⟩
  have hP : W.starProjection ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
    intro B hB
    ext x
    exact (W.starProjection_commutes_of_invariant B (hinv ⟨B, hB⟩)
      (hinv (star (⟨B, hB⟩ : M))) x).symm
  have h := DFunLike.congr_fun (hX W.starProjection hP) v
  change W.starProjection (X v) = X (W.starProjection v) at h
  rw [W.starProjection_eq_self_iff.mpr hv] at h
  obtain ⟨A, hA⟩ := W.starProjection_eq_self_iff.mp h
  exact ⟨A, A.property, hA⟩

private theorem mem_bicommutant_diagonal {ι : Type*} [Fintype ι]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) {X : K →L[ℂ] K}
    (hX : X ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K)))) :
    piLpDiagonal (K := K) ι X ∈ Set.centralizer (Set.centralizer
      (M.map (piLpDiagonal (K := K) ι) : Set (PiLp 2 (fun _ : ι ↦ K) →L[ℂ] _))) := by
  classical
  let H := PiLp 2 (fun _ : ι ↦ K)
  let d := piLpDiagonal (K := K) ι
  let J (j : ι) : K →L[ℂ] H := LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp (LinearMap.single ℂ (fun _ : ι ↦ K) j))
  have hJ (j : ι) (x : K) : J j x = PiLp.single 2 j x := rfl
  have hdiag (B : K →L[ℂ] K) (j : ι) (x : K) : d B (J j x) = J j (B x) := by
    ext i
    change B (J j x i) = J j (B x) i
    simp only [hJ, PiLp.single_apply]
    by_cases hij : i = j <;> simp [hij]
  intro T hT
  let entry (i j : ι) : K →L[ℂ] K := (PiLp.proj 2 (fun _ : ι ↦ K) i).comp (T.comp (J j))
  have hentry (i j : ι) : entry i j ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
    intro B hB
    have hh := hT (d B) (_root_.StarSubalgebra.mem_map.mpr ⟨B, hB, rfl⟩)
    ext x
    have hh' := congrArg (fun S : H →L[ℂ] H ↦ S (J j x) i) hh
    change B (T (J j x) i) = T (d B (J j x)) i at hh'
    rw [hdiag] at hh'
    exact hh'
  ext z i
  change T (d X z) i = X (T z i)
  have hz : (∑ j, J j (z j)) = z := by
    apply PiLp.ext
    intro i
    rw [PiLp.sum_apply]
    simp [hJ, PiLp.single_apply]
  conv_lhs => rw [← hz, map_sum, map_sum, PiLp.sum_apply]
  conv_rhs => rw [← hz, map_sum, PiLp.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hdiag]
  exact DFunLike.congr_fun (hX (entry i j) (hentry i j)) (z j)

/-- In finite dimension, the double centralizer of a unital star algebra of operators
is its underlying set. `module: finite-bicommutant.main` -/
theorem centralizer_centralizer_eq (M : StarSubalgebra ℂ (K →L[ℂ] K)) :
    Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = (M : Set (K →L[ℂ] K)) := by
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro X hX
  let b := stdOrthonormalBasis ℂ K
  let d := piLpDiagonal (K := K) (Fin (Module.finrank ℂ K))
  let v : PiLp 2 (fun _ : Fin (Module.finrank ℂ K) ↦ K) := WithLp.toLp 2 b
  obtain ⟨Y, hY, he⟩ := exists_apply_eq_of_mem_bicommutant (M.map d)
    (mem_bicommutant_diagonal M hX) v
  obtain ⟨A, hA, rfl⟩ := _root_.StarSubalgebra.mem_map.mp hY
  have hAX : A = X := by
    apply coe_injective
    apply b.toBasis.ext
    intro i
    exact congrArg (fun z : PiLp 2 (fun _ : Fin (Module.finrank ℂ K) ↦ K) ↦ z i) he
  exact hAX ▸ hA

end CftAnyons.StarSubalgebra
