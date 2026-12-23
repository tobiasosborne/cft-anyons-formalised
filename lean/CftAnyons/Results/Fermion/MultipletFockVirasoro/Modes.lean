/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermionModes
public import CftAnyons.Defs.FockModes
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.Results.Fermion.FermionVirasoro
import CftAnyons.Results.Fermion.FockModes
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# The modes of finitely many real fermions on the vectors of finite energy

Let the Hilbert basis `e (n, i)` of the one-particle space be indexed by the modes `n` of finitely
many real fermions `i : ι`. The vectors that the modes of high energy of every fermion map to zero
form a dense subspace, the linear span of the words in the creation operators at the `e (n, i)`
applied to the vacuum. The modes of every fermion restrict to it, and modes of different fermions
anticommute. So the sum of the operators `L n` over all fermions has the same commutator with a mode
as the operator `L n` of the fermion of this mode.
-/

@[expose] public section

open Submodule

namespace CftAnyons

/-! ### Sums of the operators of anticommuting fermions -/

namespace IsFermionModes

attribute [local instance] LieRing.ofAssociativeRing

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The operator `L m` of a real fermion commutes with an operator that anticommutes with all modes
of this fermion. -/
private theorem lie_virasoro_of_anticomm {ε : ℤ} {ψ : ℤ → Module.End ℂ V}
    (hψ : IsFermionModes ε ψ) {T : Module.End ℂ V} (hT : ∀ j, ψ j * T + T * ψ j = 0) (m : ℤ) :
    ⁅hψ.virasoro m, T⁆ = 0 := by
  have h₁ (j : ℤ) (v : V) : ψ j (T v) = -T (ψ j v) :=
    eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (hT j) v)
  refine LinearMap.ext fun v ↦ ?_
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.zero_apply,
    sub_eq_zero, hψ.virasoro_apply, hψ.virasoro_apply, map_add, map_smul]
  congr 1
  refine Eq.trans (finsum_congr fun k ↦ ?_)
    (T.toAddMonoidHom.map_finsum (hψ.finite_support m v)).symm
  simp only [h₁, map_neg, neg_neg, LinearMap.toAddMonoidHom_coe]
  split_ifs
  · rw [map_smul]
  · rw [map_zero]

/-- For finitely many real fermions, whose modes anticommute with each other, the commutator of the
sum of the operators `L m` with the mode `k` of the fermion `i` is `-(m / 2 + k + ε i / 2)` times
the mode `k + m` of the fermion `i`. -/
theorem lie_sum_virasoro_mode [Fintype ι] {ε : ι → ℤ} {ψ : ι → ℤ → Module.End ℂ V}
    (hψ : ∀ i, IsFermionModes (ε i) (ψ i))
    (hanti : ∀ i i', i ≠ i' → ∀ j k, ψ i j * ψ i' k + ψ i' k * ψ i j = 0) (i : ι) (m k : ℤ) :
    ⁅∑ i', (hψ i').virasoro m, ψ i k⁆ = -((m : ℂ) / 2 + (k + ε i / 2)) • ψ i (k + m) := by
  rw [sum_lie, Finset.sum_eq_single i, (hψ i).lie_virasoro_mode]
  · exact fun i' _ hi ↦ (hψ i').lie_virasoro_of_anticomm (fun j ↦ hanti i' i hi j k) m
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

end IsFermionModes

namespace IsFockRep

variable {ι h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-! ### The restriction of the modes -/

private theorem orthonormal_letter (e : HilbertBasis (ℕ × ι) ℂ h) (i : ι) :
    Orthonormal ℂ fun n ↦ e (n, i) :=
  e.orthonormal.comp (fun n ↦ (n, i)) fun _ _ h₁ ↦ congrArg Prod.fst h₁

/-- Modes along the vectors of different fermions anticommute. -/
private theorem fieldMode_anticomm_of_ne (hc : IsFockRep c Ω) (e : HilbertBasis (ℕ × ι) ℂ h)
    {i i' : ι} (hi : i ≠ i') (j k : ℤ) :
    fieldMode c (fun n ↦ e (n, i)) j * fieldMode c (fun n ↦ e (n, i')) k +
      fieldMode c (fun n ↦ e (n, i')) k * fieldMode c (fun n ↦ e (n, i)) j = 0 := by
  have h₁ (n m : ℕ) : inner ℂ (e (n, i)) (e (m, i')) = 0 :=
    e.orthonormal.inner_eq_zero fun h₂ ↦ hi (congrArg Prod.snd h₂)
  have h₂ (n m : ℕ) : inner ℂ (e (m, i')) (e (n, i)) = 0 := inner_eq_zero_symm.mp (h₁ n m)
  rcases j with n | n <;> rcases k with m | m <;>
    simp only [Int.ofNat_eq_natCast, fieldMode_natCast, fieldMode_negSucc]
  · exact fieldAnnihilation_anticomm hc.mul_self _ _
  · rw [fieldAnnihilation_mul_fieldCreation_add hc.mul_self, h₁, zero_smul]
  · rw [add_comm, fieldAnnihilation_mul_fieldCreation_add hc.mul_self, h₂, zero_smul]
  · exact fieldCreation_anticomm hc.mul_self _ _

private theorem fieldMode_mem_iInf (hc : IsFockRep c Ω) (e : HilbertBasis (ℕ × ι) ℂ h) (i : ι)
    (k : ℤ) {v : F} (hv : v ∈ ⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i))) :
    fieldMode c (fun n ↦ e (n, i)) k v ∈
      ⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) := by
  rw [mem_iInf] at hv ⊢
  intro i'
  obtain rfl | hi := eq_or_ne i' i
  · obtain ⟨ψ, -, hψ, -⟩ := hc.exists_isFermionModes (orthonormal_letter e i')
    exact hψ k ⟨v, hv i'⟩ ▸ (ψ k ⟨v, hv i'⟩).2
  · obtain ⟨N, hN⟩ := hv i'
    refine ⟨N, fun l hl ↦ ?_⟩
    have h₁ := DFunLike.congr_fun (hc.fieldMode_anticomm_of_ne e hi l k) v
    simpa [hN l hl] using h₁

/-- The modes along the vectors of every fermion restrict to the subspace of the vectors that the
modes of high energy of every fermion map to zero, and there they are the modes of one real fermion
with half-integer energies. The vacuum lies in the subspace, and the modes of positive energy map it
to zero. -/
theorem exists_isFermionModes_iInf (hc : IsFockRep c Ω) (e : HilbertBasis (ℕ × ι) ℂ h) :
    let D := ⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i))
    (∃ ψ : ι → ℤ → Module.End ℂ D, (∀ i, IsFermionModes 1 (ψ i)) ∧
      ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v) ∧
      Ω ∈ D ∧ ∀ i (k : ℤ), 0 ≤ k → fieldMode c (fun n ↦ e (n, i)) k Ω = 0 := by
  intro D
  have h₁ (i : ι) := hc.exists_isFermionModes (orthonormal_letter e i)
  refine ⟨⟨fun i k ↦ (fieldMode c (fun n ↦ e (n, i)) k).toLinearMap.restrict
    fun v hv ↦ hc.fieldMode_mem_iInf e i k hv, fun i ↦ ⟨fun j k ↦ ?_, fun v ↦ ?_⟩,
    fun i k v ↦ rfl⟩, mem_iInf _ |>.mpr fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨ψ, hψ, hψc, -⟩ := h₁ i
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    have h₂ := congrArg Subtype.val
      (DFunLike.congr_fun (hψ.anticomm j k) ⟨v, (mem_iInf _).mp v.2 i⟩)
    rw [LinearMap.add_apply, coe_add, mul_apply_eq_comp, mul_apply_eq_comp, hψc, hψc, hψc,
      hψc] at h₂
    refine Eq.trans h₂ ?_
    split_ifs <;> rfl
  · obtain ⟨N, hN⟩ := (mem_iInf _).mp v.2 i
    exact ⟨N, fun k hk ↦ Subtype.ext (hN k hk)⟩
  · obtain ⟨-, -, -, -, h₂, -⟩ := h₁ i
    exact h₂
  · obtain ⟨-, -, -, -, -, h₂⟩ := h₁ i
    exact h₂

section modes

attribute [local instance] LieRing.ofAssociativeRing

variable {e : HilbertBasis (ℕ × ι) ℂ h}
  {ψ : ι → ℤ → Module.End ℂ (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)}

/-- On the vectors of finite energy the modes of different fermions anticommute. -/
theorem mode_anticomm_of_ne (hc : IsFockRep c Ω)
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v) (i i' : ι) (hi : i ≠ i')
    (j k : ℤ) : ψ i j * ψ i' k + ψ i' k * ψ i j = 0 := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  rw [LinearMap.add_apply, coe_add, mul_apply_eq_comp, mul_apply_eq_comp, hψc, hψc, hψc, hψc]
  exact DFunLike.congr_fun (hc.fieldMode_anticomm_of_ne e hi j k) (v : F)

/-- On the vectors of finite energy the modes of opposite energy are adjoint to each other. -/
theorem inner_mode_iInf_left (hc : IsFockRep c Ω)
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v) (i : ι) (k : ℤ)
    (v w : (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)) :
    inner ℂ (ψ i k v) w = inner ℂ v (ψ i (-k - 1) w) := by
  obtain ⟨ψ', -, h₁, h₂, -⟩ := hc.exists_isFermionModes (orthonormal_letter e i)
  have h₃ := h₂ k ⟨v, (mem_iInf _).mp v.2 i⟩ ⟨w, (mem_iInf _).mp w.2 i⟩
  rw [coe_inner, coe_inner, h₁, h₁] at h₃
  rw [coe_inner, coe_inner, hψc, hψc]
  exact h₃

/-- The commutator of the sum of the operators `L m` with a mode, applied to a vector. -/
theorem sum_virasoro_mode_apply [Fintype ι] (hc : IsFockRep c Ω)
    (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v) (i : ι) (m k : ℤ)
    (v : (⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F)) :
    (∑ i, (hψ i).virasoro m) (ψ i k v) =
      ψ i k ((∑ i, (hψ i).virasoro m) v) - ((m : ℂ) / 2 + (k + 1 / 2)) • ψ i (k + m) v := by
  have h₁ := DFunLike.congr_fun
    (IsFermionModes.lie_sum_virasoro_mode hψ (hc.mode_anticomm_of_ne hψc) i m k) v
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.smul_apply, neg_smul, Int.cast_one] at h₁
  rw [eq_add_of_sub_eq h₁, neg_add_eq_sub]

/-- The sums of the operators `L n` with `n ≥ -1` map the vacuum to zero. -/
theorem sum_virasoro_vacuum [Fintype ι] (hc : IsFockRep c Ω) (hψ : ∀ i, IsFermionModes 1 (ψ i))
    (hψc : ∀ i k v, (ψ i k v : F) = fieldMode c (fun n ↦ e (n, i)) k v)
    (hΩ : Ω ∈ ⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i))) (n : ℤ) (hn : -1 ≤ n) :
    (∑ i, (hψ i).virasoro n) ⟨Ω, hΩ⟩ = 0 := by
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨-, -, h₀⟩ := hc.exists_isFermionModes_iInf e
  obtain ⟨h₁, h₂, h₃⟩ := (hψ i).virasoro_vacuum (Ω := ⟨Ω, hΩ⟩) fun k hk ↦
    Subtype.ext <| (hψc i k _).trans (h₀ i k (by omega))
  obtain rfl | rfl | hn : n = -1 ∨ n = 0 ∨ 1 ≤ n := by omega
  · exact h₃ odd_one
  · simpa using h₂
  · exact h₁ n hn

end modes

/-! ### Words along the Hilbert basis -/

omit [CompleteSpace F] in
/-- A vector has finitely many modes along a sequence if and only if all but finitely many
annihilation operators along the sequence map it to zero. -/
private theorem mem_finiteModeSpace_iff_finite (f : ℕ → h) (v : F) :
    v ∈ finiteModeSpace (fieldMode c f) ↔ {n | fieldAnnihilation c (f n) v ≠ 0}.Finite := by
  constructor
  · rintro ⟨N, hN⟩
    refine (Set.finite_lt_nat N.toNat).subset fun n hn ↦ ?_
    by_contra h₁
    exact hn (hN n (Int.toNat_le.mp (not_lt.mp h₁)))
  · intro hv
    obtain ⟨B, hB⟩ := hv.bddAbove
    refine ⟨B + 1, fun k hk ↦ ?_⟩
    lift k to ℕ using by omega
    by_contra h₁
    have h₂ : k ≤ B := hB h₁
    omega

omit [CompleteSpace F] in
/-- The vectors of finite energy are those with finitely many modes along the renamed basis. -/
private theorem iInf_finiteModeSpace [Finite ι] (e : ℕ × ι → h) (σ : ℕ ≃ ℕ × ι) :
    ⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) =
      finiteModeSpace (fieldMode c fun m ↦ e (σ m)) := by
  ext v
  simp only [mem_iInf, mem_finiteModeSpace_iff_finite]
  constructor
  · intro hv
    have h₁ : {p | fieldAnnihilation c (e p) v ≠ 0}.Finite := by
      refine (Set.finite_iUnion fun i ↦ (hv i).image fun n ↦ (n, i)).subset ?_
      rintro ⟨n, i⟩ hp
      exact Set.mem_iUnion.mpr ⟨i, n, hp, rfl⟩
    exact h₁.preimage σ.injective.injOn
  · intro hv i
    refine (hv.preimage (f := fun n ↦ σ.symm (n, i)) fun n _ m _ h₁ ↦
      congrArg Prod.fst (σ.symm.injective h₁)).subset fun n hn ↦ ?_
    simpa using hn

/-- Without fermions every vector is a multiple of the vacuum. -/
private theorem span_vacuum_eq_top [IsEmpty ι] (hc : IsFockRep c Ω)
    (e : HilbertBasis (ℕ × ι) ℂ h) : span ℂ {Ω} = (⊤ : Submodule ℂ F) := by
  refine hc.eq_top_of_forall_mem (isClosed_of_finiteDimensional _) (mem_span_singleton_self Ω)
    fun f x _ ↦ ?_
  have h₁ : f ∈ (span ℂ (Set.range e)).topologicalClosure := e.dense_span ▸ mem_top
  rw [Set.range_eq_empty, span_empty, (isClosed_singleton.submodule_topologicalClosure_eq :
    (⊥ : Submodule ℂ h).topologicalClosure = ⊥), mem_bot] at h₁
  rw [h₁, map_zero]
  exact zero_mem _

/-- A Hilbert basis whose index set is renamed by a bijection. -/
private theorem exists_renamed_basis (e : HilbertBasis (ℕ × ι) ℂ h) (σ : ℕ ≃ ℕ × ι) :
    ∃ e' : HilbertBasis ℕ ℂ h, (e' : ℕ → h) = fun m ↦ e (σ m) := by
  have : CompleteSpace h := e.repr.toIsometryEquiv.completeSpace
  have h₁ : Set.range (e ∘ σ) = Set.range e := σ.surjective.range_comp e
  exact ⟨HilbertBasis.mk (e.orthonormal.comp σ σ.injective) (by rw [h₁, e.dense_span]),
    HilbertBasis.coe_mk _ _⟩

/-- The vectors of finite energy form a dense subspace, the linear span of the words
`a*(e p₁) ⋯ a*(e pₘ) Ω`. -/
theorem dense_iInf_and_eq_span [Finite ι] (hc : IsFockRep c Ω) (e : HilbertBasis (ℕ × ι) ℂ h) :
    Dense ((⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) : Submodule ℂ F) : Set F) ∧
    ⨅ i, finiteModeSpace (fieldMode c fun n ↦ e (n, i)) =
      span ℂ (Set.range fun l : List (ℕ × ι) ↦ (l.map fun p ↦ fieldCreation c (e p)).prod Ω) := by
  obtain hι | hι := isEmpty_or_nonempty ι
  · rw [iInf_of_empty]
    refine ⟨dense_univ, (top_le_iff.mp ?_).symm⟩
    rw [← hc.span_vacuum_eq_top e]
    exact span_mono (Set.singleton_subset_iff.mpr ⟨[], by simp⟩)
  · obtain ⟨σ⟩ : Nonempty (ℕ ≃ ℕ × ι) := nonempty_equiv_of_countable
    obtain ⟨e', he'⟩ := exists_renamed_basis e σ
    have h₂ := hc.dense_finiteModeSpace e'
    have h₃ := hc.finiteModeSpace_eq_span e'
    rw [he'] at h₂ h₃
    rw [iInf_finiteModeSpace e σ]
    refine ⟨h₂, h₃.trans (congrArg (span ℂ) ?_)⟩
    rw [← (List.map_surjective_iff.mpr σ.surjective).range_comp]
    simp [Function.comp_def]

end IsFockRep

end CftAnyons
