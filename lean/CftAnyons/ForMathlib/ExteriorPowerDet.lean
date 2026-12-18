/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants from expanding exterior products

Expanding each factor of an exterior product in a fixed family of vectors multiplies the
product by the determinant of the coefficient matrix (`exteriorPower.ιMulti_sum_smul`). The
appended form expands only the second block of factors, and the two-slot form
(`exteriorPower.ιMulti_update_update`) expands two factors in a common pair of vectors.
-/

@[expose] public section

namespace exteriorPower

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] {p : ℕ}

/-- Expanding each factor of an exterior product in a fixed family multiplies the product by
the determinant of the coefficient matrix. -/
theorem ιMulti_sum_smul (M : Matrix (Fin p) (Fin p) R) (y : Fin p → E) :
    ιMulti R p (fun i ↦ ∑ j, M j i • y j) = M.det • ιMulti R p y := by
  have expand : ιMulti R p (fun i ↦ ∑ j, M j i • y j) =
      ∑ r : Fin p → Fin p, (∏ i, M (r i) i) • ιMulti R p (y ∘ r) := by
    rw [show ιMulti R p (fun i ↦ ∑ j, M j i • y j) =
        (ιMulti R p).toMultilinearMap (fun i ↦ ∑ j, M j i • y j) from rfl,
      MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rfl
  classical
  rw [expand, Matrix.det_apply, Finset.sum_smul]
  rw [← Finset.sum_subset (Finset.filter_subset Function.Injective Finset.univ) (s₂ := Finset.univ)]
  · refine Finset.sum_bij
      (fun r hr ↦ Equiv.ofBijective r (Finset.mem_filter.mp hr).2.bijective_of_finite)
      (fun r _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ hr₁ r₂ hr₂ h
      funext k
      simpa using Equiv.ext_iff.mp h k
    · intro σ _
      exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩,
        Equiv.ext fun k ↦ rfl⟩
    · intro r hr
      rw [show y ∘ r = y ∘ Equiv.ofBijective r (Finset.mem_filter.mp hr).2.bijective_of_finite
          from rfl, AlternatingMap.map_perm]
      simp only [Equiv.ofBijective_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul R,
        smul_smul, smul_eq_mul, mul_comm]
  · intro r _ hr
    rw [Finset.mem_filter] at hr
    push Not at hr
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp (hr (Finset.mem_univ r))
    rw [(ιMulti R p).map_eq_zero_of_eq (y ∘ r) (i := a) (j := b) (by simp [hab]) hne, smul_zero]

/-- Expanding the second block of an appended exterior product in a fixed family multiplies
the product by the determinant of the coefficient matrix. -/
theorem ιMulti_append_sum_smul {m q : ℕ} (x : Fin m → E) {w z : Fin q → E}
    (C : Matrix (Fin q) (Fin q) R) (hz : z = fun i ↦ ∑ j, C j i • w j) :
    ιMulti R (m + q) (Fin.append x z) = C.det • ιMulti R (m + q) (Fin.append x w) := by
  have hq : (ExteriorAlgebra.ιMulti R q z : ExteriorAlgebra R E) =
      C.det • ExteriorAlgebra.ιMulti R q w := by
    have h := ιMulti_sum_smul (R := R) (E := E) C w
    rw [← hz] at h
    have h' := congrArg (fun u : ⋀[R]^q E ↦ (u : ExteriorAlgebra R E)) h
    simpa only [ιMulti_apply_coe, Submodule.coe_smul] using h'
  refine Subtype.coe_injective ?_
  change (ExteriorAlgebra.ιMulti R (m + q) (Fin.append x z) : ExteriorAlgebra R E) =
    C.det • ExteriorAlgebra.ιMulti R (m + q) (Fin.append x w)
  rw [← ExteriorAlgebra.ιMulti_mul_ιMulti, ← ExteriorAlgebra.ιMulti_mul_ιMulti, hq,
    mul_smul_comm]

/-- Expanding two factors of an exterior product in a common pair of vectors multiplies the
product by the determinant of the two-by-two coefficient matrix. -/
theorem ιMulti_update_update {a b : Fin p} (hab : a ≠ b) (v : Fin p → E) (x y : E)
    (c₁ c₂ d₁ d₂ : R) :
    ιMulti R p (Function.update (Function.update v a (c₁ • x + c₂ • y)) b (d₁ • x + d₂ • y)) =
      (c₁ * d₂ - c₂ * d₁) • ιMulti R p (Function.update (Function.update v a x) b y) := by
  classical
  have hswap : ιMulti R p (Function.update (Function.update v a y) b x) =
      -ιMulti R p (Function.update (Function.update v a x) b y) := by
    have hfun : Function.update (Function.update v a y) b x =
        Function.update (Function.update v a x) b y ∘ Equiv.swap a b := by
      funext i
      by_cases ha : i = a
      · subst ha
        simp [Function.update_of_ne hab, Equiv.swap_apply_left]
      by_cases hb : i = b
      · subst hb
        simp [Function.update_self, Equiv.swap_apply_right, Function.update_of_ne hab]
      · simp [Function.update_of_ne ha, Function.update_of_ne hb,
          Equiv.swap_apply_of_ne_of_ne ha hb]
    rw [hfun]
    exact (ιMulti R p).map_swap _ hab
  have hxx (u : E) : ιMulti R p (Function.update (Function.update v a u) b u) = 0 :=
    (ιMulti R p).map_eq_zero_of_eq _ (by simp [Function.update_of_ne hab]) hab
  have term (p₁ p₂ : R) (u₁ u₂ : E) :
      ιMulti R p (Function.update (Function.update v a (p₁ • u₁)) b (p₂ • u₂)) =
        (p₁ * p₂) • ιMulti R p (Function.update (Function.update v a u₁) b u₂) := by
    rw [AlternatingMap.map_update_smul, Function.update_comm hab (p₁ • u₁) u₂ v,
      AlternatingMap.map_update_smul, Function.update_comm hab.symm u₂ u₁ v, smul_smul, mul_comm]
  have sum_a (u : E) :
      ιMulti R p (Function.update (Function.update v a (c₁ • x + c₂ • y)) b u) =
        ιMulti R p (Function.update (Function.update v a (c₁ • x)) b u) +
          ιMulti R p (Function.update (Function.update v a (c₂ • y)) b u) := by
    rw [Function.update_comm hab (c₁ • x + c₂ • y) u v, AlternatingMap.map_update_add,
      Function.update_comm hab.symm u (c₁ • x) v, Function.update_comm hab.symm u (c₂ • y) v]
  rw [AlternatingMap.map_update_add, sum_a, sum_a, term, term, term, term, hxx x, hxx y, hswap,
    smul_zero, smul_zero, smul_neg, sub_smul]
  abel

/-- Expanding disjoint pairs of factors of an exterior product, one pair at a time. The slots
`c j` and `d j` of the `j`-th pair carry combinations of the two target vectors at those
slots, with two-by-two determinant `coef j`; every other factor already agrees with the
target. The product is multiplied by the product of the pair determinants. -/
theorem ιMulti_eq_prod_smul_of_pairs {ι : Type*} (Z Y : Fin p → E) (c d : ι → Fin p)
    (coef : ι → R) (pairs : Finset ι)
    (hdisj : ∀ j ∈ pairs, ∀ j' ∈ pairs, j ≠ j' → c j ≠ c j' ∧ d j ≠ d j' ∧ c j ≠ d j')
    (hne : ∀ j ∈ pairs, c j ≠ d j)
    (hsingle : ∀ i, (∀ j ∈ pairs, i ≠ c j ∧ i ≠ d j) → Z i = Y i)
    (hpair : ∀ j ∈ pairs, ∃ c₁ c₂ d₁ d₂ : R,
      Z (c j) = c₁ • Y (c j) + c₂ • Y (d j) ∧ Z (d j) = d₁ • Y (c j) + d₂ • Y (d j) ∧
        coef j = c₁ * d₂ - c₂ * d₁) :
    ιMulti R p Z = (∏ j ∈ pairs, coef j) • ιMulti R p Y := by
  classical
  let replaced : Finset ι → Fin p → E :=
    fun S i ↦ if ∃ j ∈ S, i = c j ∨ i = d j then Y i else Z i
  have hrepl : ∀ (S : Finset ι) (i : Fin p),
      replaced S i = if ∃ j ∈ S, i = c j ∨ i = d j then Y i else Z i := fun S i ↦ rfl
  have key : ∀ S : Finset ι, S ⊆ pairs →
      ιMulti R p Z = (∏ j ∈ S, coef j) • ιMulti R p (replaced S) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      have hempty : replaced (∅ : Finset ι) = Z := by
        funext i
        rw [hrepl]
        simp
      rw [hempty, Finset.prod_empty, one_smul]
    | insert j S hjS ih =>
      intro hsub
      obtain ⟨hj, hSsub⟩ := Finset.insert_subset_iff.mp hsub
      have hnotmem (a : Fin p) (ha : ∀ j' ∈ pairs, j' ≠ j → a ≠ c j' ∧ a ≠ d j') :
          replaced S a = Z a := by
        rw [hrepl, ite_eq_right]
        push Not
        intro j' hj'
        exact ha j' (hSsub hj') (fun h ↦ hjS (h ▸ hj'))
      have haS : replaced S (c j) = Z (c j) := hnotmem _ fun j' hj' hjne ↦
        ⟨fun h ↦ (hdisj j hj j' hj' hjne.symm).1 (h), (hdisj j hj j' hj' hjne.symm).2.2⟩
      have hbS : replaced S (d j) = Z (d j) := hnotmem _ fun j' hj' hjne ↦
        ⟨fun h ↦ (hdisj j' hj' j hj hjne).2.2 h.symm, (hdisj j hj j' hj' hjne.symm).2.1⟩
      have hupd : replaced (insert j S) =
          Function.update (Function.update (replaced S) (c j) (Y (c j))) (d j) (Y (d j)) := by
        funext i
        rw [hrepl]
        by_cases hi : i = c j
        · subst hi
          rw [ite_eq_left ⟨j, Finset.mem_insert_self j S, Or.inl rfl⟩,
            Function.update_of_ne (hne j hj), Function.update_self]
        by_cases hi' : i = d j
        · subst hi'
          rw [ite_eq_left ⟨j, Finset.mem_insert_self j S, Or.inr rfl⟩, Function.update_self]
        · rw [Function.update_of_ne hi', Function.update_of_ne hi, hrepl]
          refine if_congr ?_ rfl rfl
          constructor
          · rintro ⟨j', hj', h⟩
            rcases Finset.mem_insert.mp hj' with rfl | hj'
            · rcases h with h | h
              · exact absurd h hi
              · exact absurd h hi'
            · exact ⟨j', hj', h⟩
          · rintro ⟨j', hj', h⟩
            exact ⟨j', Finset.mem_insert_of_mem hj', h⟩
      obtain ⟨c₁, c₂, d₁, d₂, hZa, hZb, hcoef⟩ := hpair j hj
      have hW : replaced S = Function.update
          (Function.update (replaced S) (c j) (c₁ • Y (c j) + c₂ • Y (d j))) (d j)
          (d₁ • Y (c j) + d₂ • Y (d j)) := by
        funext i
        by_cases hi : i = c j
        · subst hi
          rw [Function.update_of_ne (hne j hj), Function.update_self, ← hZa, haS]
        by_cases hi' : i = d j
        · subst hi'
          rw [Function.update_self, ← hZb, hbS]
        · rw [Function.update_of_ne hi', Function.update_of_ne hi]
      have step : ιMulti R p (replaced S) = coef j • ιMulti R p (replaced (insert j S)) := by
        rw [hW, hupd, ιMulti_update_update (hne j hj), ← hcoef]
      rw [ih hSsub, step, Finset.prod_insert hjS, smul_smul, mul_comm]
  have hfin : replaced pairs = Y := by
    funext i
    rw [hrepl]
    by_cases hi : ∃ j ∈ pairs, i = c j ∨ i = d j
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, hsingle i]
      push Not at hi
      exact hi
  rw [key pairs (Finset.Subset.refl pairs), hfin]

/-- Casting the degree of an exterior power along an equality of degrees commutes with
scalar multiplication. -/
theorem cast_smul {p q : ℕ} (h : p = q) (c : R) (x : ⋀[R]^p E) :
    cast (congrArg (fun n ↦ ↥(⋀[R]^n E)) h) (c • x) =
      c • cast (congrArg (fun n ↦ ↥(⋀[R]^n E)) h) x := by
  subst h
  simp

/-- Casting the degree of an exterior product reindexes its factors by the corresponding
cast of indices. -/
theorem ιMulti_cast {p q : ℕ} (h : p = q) (v : Fin p → E) :
    cast (congrArg (fun n ↦ ↥(⋀[R]^n E)) h) (ιMulti R p v) =
      ιMulti R q (v ∘ Fin.cast h.symm) := by
  subst h
  simp

/-- Casting the degree commutes with the exterior power of a linear map. -/
theorem map_cast {p q : ℕ} {F : Type*} [AddCommGroup F] [Module R F] (h : p = q)
    (f : E →ₗ[R] F) (x : ⋀[R]^p E) :
    cast (congrArg (fun n ↦ ↥(⋀[R]^n F)) h) (map p f x) =
      map q f (cast (congrArg (fun n ↦ ↥(⋀[R]^n E)) h) x) := by
  subst h
  simp

/-- Permuting the factors of an exterior product by a permutation of sign `(-1)^m`
multiplies the product by `(-1)^m`. -/
theorem ιMulti_comp_perm_eq_neg_one_pow_smul (Y : Fin p → E) (σ : Equiv.Perm (Fin p))
    {m : ℕ} (hσ : σ.sign = (-1 : ℤˣ) ^ m) :
    ιMulti R p (Y ∘ σ) = ((-1 : R) ^ m) • ιMulti R p Y := by
  rw [AlternatingMap.map_perm, hσ]
  simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- An identity between exterior products transports along an equality of degrees,
reindexing both families by the corresponding cast of indices. -/
theorem map_ιMulti_eq_of_degree_eq {p N : ℕ} (h : N = p) {F : Type*} [AddCommGroup F]
    [Module R F] (L : E →ₗ[R] F) (v : Fin p → E) (w : Fin p → F) (c : R)
    (hmain : map p L (ιMulti R p v) = c • ιMulti R p w) :
    map N L (ιMulti R N (v ∘ Fin.cast h)) = c • ιMulti R N (w ∘ Fin.cast h) := by
  subst h
  exact hmain

end exteriorPower

namespace OrthonormalBasis

open scoped InnerProductSpace

/-- A standard basis vector of `EuclideanSpace ℂ (Fin n)` expanded in an orthonormal basis. -/
theorem single_eq_sum {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (y : Fin n) :
    EuclideanSpace.single y 1 = ∑ k, star (e k y) • e k := by
  classical
  rw [← e.sum_repr (EuclideanSpace.single y 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [e.repr_apply_apply, EuclideanSpace.inner_single_right]
  simp

/-- Expanding the site factors of an appended exterior product in an orthonormal basis
multiplies it by the determinant of the conjugate transpose of the basis matrix. -/
theorem ιMulti_append_single {n p : ℕ} (e : OrthonormalBasis (Fin n) ℂ
      (EuclideanSpace ℂ (Fin n))) {F : Type*} [AddCommGroup F] [Module ℂ F]
    (D₀ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] F) (u : Fin p → F) :
    exteriorPower.ιMulti ℂ (p + n) (Fin.append u (fun y ↦ D₀ (EuclideanSpace.single y 1))) =
      (Matrix.det (Matrix.conjTranspose (Matrix.of fun y k ↦ e k y))) •
        exteriorPower.ιMulti ℂ (p + n) (Fin.append u (fun k ↦ D₀ (e k))) := by
  have hz : (fun y ↦ D₀ (EuclideanSpace.single y 1)) =
      fun y ↦ ∑ k, Matrix.conjTranspose (Matrix.of fun y k ↦ e k y) k y • D₀ (e k) := by
    funext y
    rw [e.single_eq_sum y, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Matrix.conjTranspose_apply]
    rfl
  exact exteriorPower.ιMulti_append_sum_smul u _ hz

/-- The exterior power of a linear map applied to an appended exterior product whose last
factors are site vectors, expanded in an orthonormal basis. -/
theorem map_ιMulti_append_single {n p : ℕ} (e : OrthonormalBasis (Fin n) ℂ
      (EuclideanSpace ℂ (Fin n))) {F G : Type*} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G] (D₀ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] F) (u : Fin p → F)
    (L : F →ₗ[ℂ] G) :
    exteriorPower.map (p + n) L
        (exteriorPower.ιMulti ℂ (p + n)
          (Fin.append u (fun y ↦ D₀ (EuclideanSpace.single y 1)))) =
      (Matrix.det (Matrix.conjTranspose (Matrix.of fun y k ↦ e k y))) •
        exteriorPower.ιMulti ℂ (p + n) (L ∘ Fin.append u (fun k ↦ D₀ (e k))) := by
  rw [e.ιMulti_append_single D₀ u, map_smul, exteriorPower.map_apply_ιMulti]

end OrthonormalBasis
