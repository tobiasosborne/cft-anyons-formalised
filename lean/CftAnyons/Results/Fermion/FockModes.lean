/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermionModes
public import CftAnyons.Defs.FockModes
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# The modes of a Fock representation on the vectors of finite energy

In a Fock representation the modes along a Hilbert basis map the subspace of the vectors that all
modes of high energy map to zero into itself. There they are the modes of one real fermion with
half-integer energies. The subspace is dense. It is the linear span of the vectors that finitely
many creation operators make from the vacuum.
-/

@[expose] public section

open Submodule

namespace CftAnyons.IsFockRep

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-! ### Relations of the modes -/

private theorem fieldMode_anticomm (hc : IsFockRep c Ω) {e : ℕ → h} (he : Orthonormal ℂ e)
    (j k : ℤ) : fieldMode c e j * fieldMode c e k + fieldMode c e k * fieldMode c e j =
      if j + k + 1 = 0 then 1 else 0 := by
  have key (n m : ℕ) : fieldAnnihilation c (e n) * fieldCreation c (e m) +
      fieldCreation c (e m) * fieldAnnihilation c (e n) = if n = m then 1 else 0 := by
    rw [fieldAnnihilation_mul_fieldCreation_add hc.mul_self, orthonormal_iff_ite.mp he]
    split_ifs <;> simp
  rcases j with n | n <;> rcases k with m | m <;>
    simp only [Int.ofNat_eq_natCast, fieldMode_natCast, fieldMode_negSucc]
  · rw [fieldAnnihilation_anticomm hc.mul_self, ite_eq_right (by omega)]
  · rw [key]
    exact if_congr (by omega) rfl rfl
  · rw [add_comm, key]
    exact if_congr (by omega) rfl rfl
  · rw [fieldCreation_anticomm hc.mul_self, ite_eq_right (by omega)]

private theorem inner_fieldMode_left (hc : IsFockRep c Ω) (e : ℕ → h) (k : ℤ) (v w : F) :
    inner ℂ (fieldMode c e k v) w = inner ℂ v (fieldMode c e (-k - 1) w) := by
  rcases k with n | n
  · rw [show -Int.ofNat n - 1 = Int.negSucc n by simp only [Int.ofNat_eq_natCast]; omega,
      Int.ofNat_eq_natCast, fieldMode_natCast, fieldMode_negSucc,
      ← adjoint_fieldAnnihilation hc.isSelfAdjoint, ContinuousLinearMap.adjoint_inner_right]
  · rw [show -Int.negSucc n - 1 = n by omega, fieldMode_natCast, fieldMode_negSucc,
      hc.inner_fieldCreation_left]

private theorem fieldMode_vacuum (hc : IsFockRep c Ω) (e : ℕ → h) (k : ℤ) (hk : 0 ≤ k) :
    fieldMode c e k Ω = 0 := by
  lift k to ℕ using hk
  exact hc.fieldAnnihilation_vacuum _

private theorem vacuum_mem (hc : IsFockRep c Ω) (e : ℕ → h) :
    Ω ∈ finiteModeSpace (fieldMode c e) :=
  ⟨0, hc.fieldMode_vacuum e⟩

private theorem fieldMode_mem (hc : IsFockRep c Ω) {e : ℕ → h} (he : Orthonormal ℂ e) (l : ℤ)
    {v : F} (hv : v ∈ finiteModeSpace (fieldMode c e)) :
    fieldMode c e l v ∈ finiteModeSpace (fieldMode c e) := by
  obtain ⟨N, hN⟩ := hv
  refine ⟨max N (-l), fun k hk ↦ ?_⟩
  have h₁ := DFunLike.congr_fun (hc.fieldMode_anticomm he k l) v
  rw [ite_eq_right (by omega)] at h₁
  simpa [hN k (by omega)] using h₁

/-- The modes of a Fock representation along an orthonormal sequence restrict to the subspace of the
vectors that the modes of high energy map to zero, and there they are the modes of one real fermion
with half-integer energies. The modes of opposite energy are adjoint to each other. The vacuum lies
in the subspace and the modes of positive energy map it to zero. `module: fock-modes.modes` -/
theorem exists_isFermionModes (hc : IsFockRep c Ω) {e : ℕ → h} (he : Orthonormal ℂ e) :
    ∃ ψ : ℤ → Module.End ℂ (finiteModeSpace (fieldMode c e)), IsFermionModes 1 ψ ∧
      (∀ k v, (ψ k v : F) = fieldMode c e k v) ∧
      (∀ k v w, inner ℂ (ψ k v) w = inner ℂ v (ψ (-k - 1) w)) ∧
      Ω ∈ finiteModeSpace (fieldMode c e) ∧ ∀ k : ℤ, 0 ≤ k → fieldMode c e k Ω = 0 := by
  refine ⟨fun k ↦ (fieldMode c e k).toLinearMap.restrict fun v hv ↦ hc.fieldMode_mem he k hv,
    ⟨fun j k ↦ LinearMap.ext fun v ↦ Subtype.ext ?_, fun v ↦ ?_⟩, fun k v ↦ rfl,
    fun k v w ↦ hc.inner_fieldMode_left e k v w, hc.vacuum_mem e, hc.fieldMode_vacuum e⟩
  · refine (DFunLike.congr_fun (hc.fieldMode_anticomm he j k) (v : F)).trans ?_
    split_ifs <;> rfl
  · obtain ⟨N, hN⟩ := v.2
    exact ⟨N, fun k hk ↦ Subtype.ext (hN k hk)⟩

/-! ### Words along a Hilbert basis -/

/-- The span of the words in the creation operators along `e`. -/
private noncomputable def wordSpan (c : h →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (e : ℕ → h) :
    Submodule ℂ F :=
  span ℂ (Set.range fun l : List ℕ ↦ (l.map fun n ↦ fieldCreation c (e n)).prod Ω)

omit [CompleteSpace F] in
private theorem vacuum_mem_wordSpan (e : ℕ → h) : Ω ∈ wordSpan c Ω e :=
  subset_span ⟨[], by simp⟩

omit [CompleteSpace F] in
private theorem fieldCreation_mem_wordSpan (e : ℕ → h) (n : ℕ) {x : F}
    (hx : x ∈ wordSpan c Ω e) : fieldCreation c (e n) x ∈ wordSpan c Ω e := by
  have h₁ : wordSpan c Ω e ≤ (wordSpan c Ω e).comap (fieldCreation c (e n)).toLinearMap := by
    refine span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact subset_span ⟨n :: l, by simp⟩
  exact h₁ hx

private theorem wordSpan_le (hc : IsFockRep c Ω) {e : ℕ → h} (he : Orthonormal ℂ e) :
    wordSpan c Ω e ≤ finiteModeSpace (fieldMode c e) := by
  refine span_le.mpr ?_
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => simpa using hc.vacuum_mem e
  | cons n l ih => simpa using hc.fieldMode_mem he (Int.negSucc n) ih

/-- A closed subspace that contains a Hilbert basis is everything. -/
private theorem mem_of_basis_mem (e : HilbertBasis ℕ ℂ h) {G : Submodule ℂ h}
    (hG : IsClosed (G : Set h)) (he : ∀ n, e n ∈ G) (f : h) : f ∈ G := by
  have h₁ : (span ℂ (Set.range e)).topologicalClosure ≤ G :=
    topologicalClosure_minimal _ (span_le.mpr (Set.range_subset_iff.mpr he)) hG
  exact h₁ (e.dense_span ▸ mem_top)

private theorem dense_wordSpan (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) :
    Dense (wordSpan c Ω e : Set F) := by
  let K := (wordSpan c Ω e).topologicalClosure
  have hK : IsClosed (K : Set F) := isClosed_topologicalClosure _
  have h₁ (f : h) {x : F} (hx : x ∈ K) : fieldCreation c f x ∈ K := by
    let A : h →ₗ[ℂ] F :=
      { toFun f := fieldCreation c f x
        map_add' f g := by simp
        map_smul' z f := by simp }
    have hA : Continuous A :=
      (continuous_fieldCreation hc.isSelfAdjoint hc.mul_self).clm_apply continuous_const
    have he (n : ℕ) : fieldCreation c (e n) x ∈ K :=
      map_mem_closure (s := (wordSpan c Ω e : Set F)) (t := (wordSpan c Ω e : Set F))
        (fieldCreation c (e n)).continuous hx fun y hy ↦ fieldCreation_mem_wordSpan e n hy
    have hG : IsClosed ((K.comap A : Submodule ℂ h) : Set h) := hK.preimage hA
    exact mem_of_basis_mem e hG he f
  have h₂ : span ℂ (Set.range fun l : List h ↦ (l.map (fieldCreation c)).prod Ω) ≤ K := ?_
  · exact dense_closure.mp (hc.dense_span_words.mono h₂)
  refine span_le.mpr ?_
  rintro _ ⟨l, rfl⟩
  induction l with
  | nil => simpa using (wordSpan c Ω e).le_topologicalClosure (vacuum_mem_wordSpan e)
  | cons f l ih => simpa using h₁ f ih

/-- A vector that all annihilation operators along a Hilbert basis map to zero is a multiple of the
vacuum. -/
private theorem eq_smul_vacuum (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) {v : F}
    (hv : ∀ n, fieldAnnihilation c (e n) v = 0) : v = (inner ℂ Ω v : ℂ) • Ω := by
  let G : Submodule ℂ h :=
    { carrier := {f | fieldAnnihilation c f v = 0}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ by simp_all
      smul_mem' := fun z f hf ↦ by simp_all }
  have hG : IsClosed (G : Set h) := isClosed_eq
    ((continuous_fieldAnnihilation hc.isSelfAdjoint hc.mul_self).clm_apply continuous_const)
    continuous_const
  refine sub_eq_zero.mp (hc.eq_zero_of_fieldAnnihilation (fun f ↦ ?_) ?_)
  · have h₁ : fieldAnnihilation c f v = 0 := mem_of_basis_mem e hG hv f
    rw [map_sub, map_smul, h₁, hc.fieldAnnihilation_vacuum, smul_zero, sub_zero]
  · simp [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hc.norm_vacuum]

/-- If the annihilation operators at `e n` with `n ≥ N` map a vector to zero, then the vector is a
combination of words. -/
private theorem mem_wordSpan (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) (N : ℕ) :
    ∀ v : F, (∀ n, N ≤ n → fieldAnnihilation c (e n) v = 0) → v ∈ wordSpan c Ω e := by
  have hsq (f : h) (x : F) : fieldAnnihilation c f (fieldAnnihilation c f x) = 0 :=
    DFunLike.congr_fun (fieldAnnihilation_mul_self hc.mul_self f) x
  have hanti (f g : h) (x : F) (hx : fieldAnnihilation c f x = 0) :
      fieldAnnihilation c f (fieldAnnihilation c g x) = 0 := by
    simpa [hx] using DFunLike.congr_fun (fieldAnnihilation_anticomm hc.mul_self f g) x
  induction N with
  | zero =>
    intro v hv
    rw [hc.eq_smul_vacuum e fun n ↦ hv n n.zero_le]
    exact smul_mem _ _ (vacuum_mem_wordSpan _)
  | succ N ih =>
    intro v hv
    have h₁ : v = fieldAnnihilation c (e N) (fieldCreation c (e N) v) +
        fieldCreation c (e N) (fieldAnnihilation c (e N) v) := by
      rw [hc.fieldAnnihilation_fieldCreation_apply, sub_add_cancel,
        orthonormal_iff_ite.mp e.orthonormal, ite_eq_left rfl, one_smul]
    rw [h₁]
    refine add_mem (ih _ fun n hn ↦ ?_)
      (fieldCreation_mem_wordSpan _ N (ih _ fun n hn ↦ ?_)) <;>
      obtain rfl | hn := hn.eq_or_lt
    · exact hsq _ _
    · refine hanti _ _ _ ?_
      rw [hc.fieldAnnihilation_fieldCreation_apply, hv n hn,
        orthonormal_iff_ite.mp e.orthonormal, ite_eq_right hn.ne', zero_smul, map_zero, sub_zero]
    · exact hsq _ _
    · exact hanti _ _ _ (hv n hn)

/-- For the modes along a Hilbert basis the subspace is the linear span of the vectors
`a*(e n₁) ⋯ a*(e nₘ) Ω`. `module: fock-modes.span` -/
theorem finiteModeSpace_eq_span (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) :
    finiteModeSpace (fieldMode c e) =
      span ℂ (Set.range fun l : List ℕ ↦ (l.map fun n ↦ fieldCreation c (e n)).prod Ω) := by
  refine le_antisymm ?_ (hc.wordSpan_le e.orthonormal)
  rintro v ⟨N, hN⟩
  exact hc.mem_wordSpan e N.toNat v fun n hn ↦ hN n (Int.toNat_le.mp hn)

/-- For the modes along a Hilbert basis the subspace is dense. `module: fock-modes.dense` -/
theorem dense_finiteModeSpace (hc : IsFockRep c Ω) (e : HilbertBasis ℕ ℂ h) :
    Dense (finiteModeSpace (fieldMode c e) : Set F) :=
  (hc.dense_wordSpan e).mono (hc.wordSpan_le e.orthonormal)

end CftAnyons.IsFockRep
