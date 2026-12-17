/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.AnnulusOperator
public import CftAnyons.Results.Fusion.CyclicHamiltonian
public import CftAnyons.Results.Fusion.InverseTwistScalar
public import CftAnyons.Results.Fusion.LatticeAnnulus
public import CftAnyons.Results.Fusion.LayeredHeat
import CftAnyons.Results.Fusion.StandardDuals
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The lattice annulus of a puncture

Module `annulus-heat`. The Hamiltonian `H` of the ring with `M` cells round a puncture `z = (a, e)`
is the sum of the rotated copies `B_[j]` of a self-adjoint bond `B`, and the annulus operators are
`A(t, l) = exp (-t D) U ^ l` with the rotation `U` and the generator `D = M / (2π v) (H - E)`. This
file applies the results on abstract cyclic Hamiltonians and on layered products to them.

The momenta lie in `s₀ + ℤ`, where `exp (2πi s₀) • inverseTwist z a' = 𝟙`. That
`Center.inverseTwist` is the inverse of the ribbon twist of the centre is not proved here and not
used. No positivity of `D` and no bound uniform in `M` is claimed.

## Main results

* `CategoryTheory.Center.isLeast_vacuumEnergy`: `E` is the least eigenvalue of the vacuum ring.
* `CategoryTheory.Center.ringHamiltonian_symmetry`: `H` and `D` are self-adjoint and commute with
  `U`.
* `CategoryTheory.Center.exists_spin`, `ring_momenta`: the momenta of the ring.
* `CategoryTheory.Center.annulusOp_semigroup`, `annulusOp_sectors`, `norm_annulusOp`: the annulus
  operators.
* `CategoryTheory.Center.exists_arcOp_eq_exp`, `tendsto_layered_annulusOp`: `exp (-t D)` is a limit
  of products of operators on arcs.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons NormedSpace Filter Topology
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The exponential of an operator on an arc is an operator on the same arc.
`module: annulus-heat.local` -/
theorem exists_arcOp_eq_exp (z : Center C) (a' Y Y' : C) [ExactPairing z.1 a'] [ExactPairing Y Y']
    {k n M : ℕ} (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) (s : ℂ) (j : ℤ) :
    ∃ S : tensorPow Y k ⟶ tensorPow Y k,
      exp (s • ringOp a' (arcOp z Y Y' h j B)) = ringOp a' (arcOp z Y Y' h j S) := by
  let L : (tensorPow Y k ⟶ tensorPow Y k) →ₗ[ℂ] (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M) :=
    { toFun T := ringOp a' (arcOp z Y Y' h j T)
      map_add' S T := by simp
      map_smul' c T := by simp }
  have hpow (q : ℕ) : ∃ S, L S = L B ^ q := by
    induction q with
    | zero => exact ⟨𝟙 _, by simp [L]⟩
    | succ q ih =>
      obtain ⟨S, hS⟩ := ih
      exact ⟨B ≫ S, by simp only [pow_succ, ← hS]; simp [L, arcOp_comp]⟩
  have hmem : exp (s • L B) ∈ (L.range : Set (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M)) := by
    refine (Submodule.isClosed_of_finiteDimensional L.range).mem_of_tendsto
      (exp_series_hasSum_exp' (𝕂 := ℂ) (s • L B)) (.of_forall fun F ↦ ?_)
    refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
    rw [smul_pow]
    exact Submodule.smul_mem _ _ (hpow q)
  obtain ⟨S, hS⟩ := hmem
  exact ⟨S, hS.symm⟩

/-- A centre object with unitary half-braiding and only scalar endomorphisms has a spin: a real `s₀`
with `exp (2πi s₀) • inverseTwist z a' = 𝟙`.
`module: annulus-heat.spin` -/
theorem exists_spin (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (h : ∀ h : z ⟶ z, ∃ c : ℂ, h.f = c • 𝟙 z.1) :
    ∃ s₀ : ℝ, Complex.exp (2 * Real.pi * Complex.I * s₀) • inverseTwist z a' = 𝟙 z.1 := by
  obtain ⟨ω, hω, hωz⟩ := exists_smul_inverseTwist_eq z hz a' h
  refine ⟨ω.arg / (2 * Real.pi), ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : 2 * Real.pi * Complex.I * (ω.arg / (2 * Real.pi) : ℝ) = ω.arg * Complex.I := by
    push_cast
    field_simp
  have hω' := Complex.norm_mul_exp_arg_mul_I ω
  rw [hω, Complex.ofReal_one, one_mul] at hω'
  rw [e, hω', hωz]

section Sum

variable {z : Center C} {a' Y Y' : C} [ExactPairing z.1 a'] [ExactPairing Y Y'] {k n M : ℕ}

/-- The Hamiltonian as a sum over the sites `ZMod M`. -/
private theorem sum_eq_ringOp_ringHamiltonian [NeZero M] (h : k + n = M)
    (B : tensorPow Y k ⟶ tensorPow Y k) {b : ZMod M → RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M}
    (hb : ∀ j : ℤ, b j = ringOp a' (arcOp z Y Y' h j B)) :
    ∑ j, b j = ringOp a' (ringHamiltonian z Y Y' h B) := by
  rw [ringHamiltonian, ringOp_sum]
  refine Finset.sum_nbij' ZMod.val (fun i ↦ (i : ZMod M)) (fun j _ ↦ Finset.mem_range.2 j.val_lt)
    (fun i _ ↦ Finset.mem_univ _) (fun j _ ↦ ZMod.natCast_zmod_val j)
    (fun i hi ↦ ZMod.val_cast_of_lt (Finset.mem_range.1 hi)) fun j _ ↦ ?_
  rw [← hb, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem ringOp_ringGenerator (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) (v : ℝ) :
    ringOp a' (ringGenerator z Y Y' h B v) = (M / (2 * Real.pi * v) : ℂ) •
      (ringOp a' (ringHamiltonian z Y Y' h B) - (vacuumEnergy Y Y' h B : ℂ) • 1) := rfl

end Sum

section Standard

variable (z : Center C) (hz : z.2.IsUnitary) (a' Y Y' : C) [ExactPairing z.1 a']
  [IsStandard z.1 a'] [ExactPairing Y Y'] [IsStandard Y Y'] {k n M : ℕ} [NeZero M]

include hz

/-- The Hamiltonian `H` and the generator `D` of the punctured ring are self-adjoint and commute
with the rotation.
`module: annulus-heat.symmetry` -/
theorem ringHamiltonian_symmetry (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) (hB : B† = B)
    (v : ℝ) :
    IsSelfAdjoint (ringOp a' (ringHamiltonian z Y Y' h B)) ∧
    IsSelfAdjoint (ringOp a' (ringGenerator z Y Y' h B v)) ∧
    Commute (ringOp a' (ringHamiltonian z Y Y' h B))
      (ringOp a' (ringRotation z Y Y' M).toLinearMap) ∧
    Commute (ringOp a' (ringGenerator z Y Y' h B v))
      (ringOp a' (ringRotation z Y Y' M).toLinearMap) := by
  obtain ⟨-, b, hb, hsa, hU, -⟩ := ring_setting z hz a' Y Y' h B hB
  obtain ⟨h₁, h₂⟩ := isSelfAdjoint_sum_and_commute _ M b hsa hU
  rw [sum_eq_ringOp_ringHamiltonian h B hb] at h₁ h₂
  rw [ringOp_ringGenerator]
  refine ⟨h₁, .smul ?_ (h₁.sub (.smul ?_ (.one _))), h₂, ?_⟩
  · simp [isSelfAdjoint_iff]
  · simp [isSelfAdjoint_iff]
  · exact (h₂.sub_left ((Commute.one_left _).smul_left _)).smul_left _

/-- The momentum projections of the punctured ring, for labels in `s₀ + ℤ`. They are orthogonal
projections, depend on the label modulo `M`, commute with the Hamiltonian, are eigenprojections of
the rotation, are mutually orthogonal, and sum to the identity over `M` consecutive labels.
`module: annulus-heat.momenta` -/
theorem ring_momenta (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) (hB : B† = B) (s₀ : ℝ)
    (hs : Complex.exp (2 * Real.pi * Complex.I * s₀) • inverseTwist z a' = 𝟙 z.1) :
    let P := fun m : ℤ ↦
      momentumProj (ringOp a' (ringRotation z Y Y' M).toLinearMap) M (s₀ + m)
    (∀ m, IsStarProjection (P m) ∧ P (m + M) = P m ∧
      Commute (ringOp a' (ringHamiltonian z Y Y' h B)) (P m) ∧
      ringOp a' (ringRotation z Y Y' M).toLinearMap * P m =
        Complex.exp (2 * Real.pi * Complex.I * (s₀ + m) / M) • P m) ∧
    (∀ m m' : ℤ, ¬ (M : ℤ) ∣ m - m' → P m * P m' = 0) ∧
    ∀ m : ℤ, ∑ r ∈ Finset.range M, P (m + r) = 1 := by
  intro P
  obtain ⟨h₁, h₂, h₃, h₄⟩ := momentumProj_spec _ M s₀ (NeZero.pos M)
    (ringOp_ringRotation_mem_unitary z hz a' Y Y' M)
    (ringOp_ringRotation_pow z hz a' Y Y' M (NeZero.pos M) _ hs)
  refine ⟨fun m ↦ ⟨(h₁ m).1, ?_, h₄ _ (ringHamiltonian_symmetry z hz a' Y Y' h B hB 0).2.2.1 _,
    (h₁ m).2.2⟩, h₂, fun m ↦ ?_⟩
  · simpa [P, add_assoc] using (h₁ m).2.1
  · simpa [P, add_assoc] using h₃ m

omit [NeZero M] in
/-- The rotation as an element of the unitary group. -/
private theorem exists_unitary_annulusOp (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k)
    (v : ℝ) : ∃ u : unitary (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M),
      (u : RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M) =
        ringOp a' (ringRotation z Y Y' M).toLinearMap ∧
      ∀ (t : ℝ) (l : ℤ), annulusOp z a' Y Y' h B v t l =
        exp ((-t : ℂ) • ringOp a' (ringGenerator z Y Y' h B v)) *
          ((u ^ l : unitary (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M)) :
            RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M) :=
  ⟨⟨_, ringOp_ringRotation_mem_unitary z hz a' Y Y' M⟩, rfl, fun t l ↦ by
    rw [annulusOp, coe_zpow_eq_ringOp a' (e := ringRotation z Y Y' M) rfl l]⟩

/-- The annulus operators `A(t, l)` of the punctured ring form a semigroup with involution, and
`A(t, 0)` is positive for every real `t`.
`module: annulus-heat.semigroup` -/
theorem annulusOp_semigroup (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) (hB : B† = B)
    (v : ℝ) :
    annulusOp z a' Y Y' h B v 0 0 = 1 ∧
    (∀ t t' l l', annulusOp z a' Y Y' h B v t l * annulusOp z a' Y Y' h B v t' l' =
      annulusOp z a' Y Y' h B v (t + t') (l + l')) ∧
    (∀ t l, star (annulusOp z a' Y Y' h B v t l) = annulusOp z a' Y Y' h B v t (-l)) ∧
    (∀ t l, star (annulusOp z a' Y Y' h B v t l) * annulusOp z a' Y Y' h B v t l =
      annulusOp z a' Y Y' h B v (2 * t) 0) ∧
    ∀ t, (annulusOp z a' Y Y' h B v t 0).IsPositive := by
  obtain ⟨u, hu, hA⟩ := exists_unitary_annulusOp z hz a' Y Y' h B v
  obtain ⟨-, hD, -, hDU⟩ := ringHamiltonian_symmetry z hz a' Y Y' h B hB v
  simp only [hA]
  exact heat_rotation_semigroup u _ hD (hu ▸ hDU)

/-- A full turn multiplies the annulus operator by `exp (2πi s₀)`, and on the momentum sector of `s`
in `s₀ + ℤ` the rotation in `A(t, l)` acts by `exp (2πi s l / M)`. The bond need not be
self-adjoint.
`module: annulus-heat.sectors` -/
theorem annulusOp_sectors (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) (s₀ : ℝ)
    (hs : Complex.exp (2 * Real.pi * Complex.I * s₀) • inverseTwist z a' = 𝟙 z.1) (v t : ℝ)
    (l : ℤ) :
    annulusOp z a' Y Y' h B v t (l + M) =
      Complex.exp (2 * Real.pi * Complex.I * s₀) • annulusOp z a' Y Y' h B v t l ∧
    ∀ m : ℤ, annulusOp z a' Y Y' h B v t l *
        momentumProj (ringOp a' (ringRotation z Y Y' M).toLinearMap) M (s₀ + m) =
      Complex.exp (2 * Real.pi * Complex.I * (s₀ + m) * l / M) •
        (annulusOp z a' Y Y' h B v t 0 *
          momentumProj (ringOp a' (ringRotation z Y Y' M).toLinearMap) M (s₀ + m)) := by
  obtain ⟨u, hu, hA⟩ := exists_unitary_annulusOp z hz a' Y Y' h B v
  have hU := ringOp_ringRotation_pow z hz a' Y Y' M (NeZero.pos M) _ hs
  simp only [hA, ← hu, zpow_zero, OneMemClass.coe_one, mul_one] at hU ⊢
  exact heat_rotation_sectors u M s₀ (NeZero.pos M) hU _ t l

/-- The norm of the annulus operator is `exp (-t m)` for `t ≥ 0`, with the least spectral value `m`
of the generator.
`module: annulus-heat.norm` -/
theorem norm_annulusOp (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) (hB : B† = B)
    (v m : ℝ) (hm : IsLeast (spectrum ℝ (ringOp a' (ringGenerator z Y Y' h B v))) m) (t : ℝ)
    (ht : t ≥ 0) (l : ℤ) : ‖annulusOp z a' Y Y' h B v t l‖ = Real.exp (-t * m) := by
  obtain ⟨u, -, hA⟩ := exists_unitary_annulusOp z hz a' Y Y' h B v
  rw [hA]
  exact norm_heat_rotation u _ (ringHamiltonian_symmetry z hz a' Y Y' h B hB v).2.1 m hm t ht l

/-- The heat on the punctured ring is a limit of powers of a product of `2 * k - 1` layers, each a
product of exponentials of operators on disjoint arcs, up to the scalar of the vacuum energy. Within
a layer the order of the factors is arbitrary. The module assumes `2 * k < M`, which is not needed.
`module: annulus-heat.factorisation` -/
theorem tendsto_layered_annulusOp (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k)
    (hB : B† = B) (hk : 1 ≤ k) :
    ∃ c : ZMod M → Fin (2 * k - 1),
      (∀ i j, i ≠ j → c i = c j → Disjoint (cyclicArc M k i) (cyclicArc M k j)) ∧
      ∀ w : Fin (2 * k - 1) → List (ZMod M), (∀ r, (w r).Nodup ∧ ∀ j, j ∈ w r ↔ c j = r) →
      ∀ v t : ℝ, Tendsto (fun q : ℕ ↦
        Complex.exp (t * M / (2 * Real.pi * v) * vacuumEnergy Y Y' h B) •
          (List.ofFn fun r ↦ ((w r).map fun j ↦ exp ((-(t * M / (2 * Real.pi * v * q)) : ℂ) •
            ringOp a' (arcOp z Y Y' h j.val B))).prod).prod ^ q)
        atTop (𝓝 (annulusOp z a' Y Y' h B v t 0)) := by
  obtain ⟨c, hc⟩ := exists_layers_cyclicArc M k hk
  refine ⟨c, hc, fun w hw v t ↦ ?_⟩
  obtain ⟨-, b, hb, -, -, hcomm⟩ := ring_setting z hz a' Y Y' h B hB
  set α : ℂ := t * M / (2 * Real.pi * v) with hα
  have key := tendsto_layered_exp_pow c hc (fun j ↦ (-α) • b j)
    (fun i j hij ↦ ((hcomm i j hij).smul_left _).smul_right _) w hw
  have hterm (q : ℕ) (j : ZMod M) : (q : ℂ)⁻¹ • (-α) • b j =
      (-(t * M / (2 * Real.pi * v * q)) : ℂ) • ringOp a' (arcOp z Y Y' h j.val B) := by
    rw [← hb, Int.cast_natCast, ZMod.natCast_zmod_val, smul_smul, hα]
    congr 1
    ring
  simp only [hterm, ← Finset.smul_sum, sum_eq_ringOp_ringHamiltonian h B hb] at key
  have hexp : annulusOp z a' Y Y' h B v t 0 = Complex.exp (α * vacuumEnergy Y Y' h B) •
      exp ((-α) • ringOp a' (ringHamiltonian z Y Y' h B)) := by
    have e : (-t : ℂ) • ringOp a' (ringGenerator z Y Y' h B v) =
        algebraMap ℂ _ (α * vacuumEnergy Y Y' h B) +
          (-α) • ringOp a' (ringHamiltonian z Y Y' h B) := by
      rw [ringOp_ringGenerator, Algebra.algebraMap_eq_smul_one, smul_sub, smul_sub, smul_smul,
        smul_smul, smul_smul, sub_eq_neg_add, ← neg_smul, hα]
      congr 2 <;> ring
    let := NormedAlgebra.restrictScalars ℚ ℂ (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M)
    rw [annulusOp, e, exp_add_of_commute (Algebra.commutes _ _), ← algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, smul_one_mul, Complex.exp_eq_exp_ℂ, zpow_zero]
    exact mul_one _
  rw [hexp]
  exact key.const_smul _

end Standard

/-- The vacuum energy is the least real eigenvalue of the Hamiltonian of the ring without a
puncture, if the ring has a nonzero state.
`module: annulus-heat.vacuum` -/
theorem isLeast_vacuumEnergy (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {k n M : ℕ} [NeZero M]
    (h : k + n = M) (B : tensorPow Y k ⟶ tensorPow Y k) (hB : B† = B)
    (hne : ∃ f : 𝟙_ C ⟶ tensorPow Y M, f ≠ 0) :
    IsLeast {E : ℝ | Module.End.HasEigenvalue (ringHamiltonian (𝟙_ (Center C)) Y Y' h B) (E : ℂ)}
      (vacuumEnergy Y Y' h B) := by
  obtain ⟨a', _, _⟩ := hasStandardDuals (C := C) (𝟙_ (Center C)).1
  have hsa := (ringHamiltonian_symmetry (𝟙_ (Center C)) (isUnitary C).prop_unit a' Y Y' h B hB
    0).1.isSymmetric
  obtain ⟨f, hf⟩ := hne
  have : Nontrivial ((𝟙_ (Center C)).1 ⟶ tensorPow Y M) := ⟨f, 0, hf⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (ringHamiltonian (𝟙_ (Center C)) Y Y' h B)
  have hμ' : (μ.re : ℂ) = μ := Complex.conj_eq_iff_re.1 (hsa.conj_eigenvalue_eq_self hμ)
  have hfin := (Module.End.finite_hasEigenvalue (ringHamiltonian (𝟙_ (Center C)) Y Y' h B)).preimage
    Complex.ofReal_injective.injOn
  exact ⟨Set.Nonempty.csInf_mem ⟨μ.re, hμ'.symm ▸ hμ⟩ hfin, fun E hE ↦ csInf_le hfin.bddBelow hE⟩

end CategoryTheory.Center
