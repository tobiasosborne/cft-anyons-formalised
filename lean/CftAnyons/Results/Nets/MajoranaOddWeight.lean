/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.MobiusSector
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.MajoranaHeat
import CftAnyons.Results.Nets.MajoranaOddSector
import CftAnyons.Results.Nets.SpinorMobius

/-!
# The odd part of the real free fermion has conformal weight one half

Let `(c, Ω)` be a Fock representation of `ℓ²(ℕ)`, the one-particle space of the real fermion on the
circle, `j : H → F` an even part and `j₁ : K → F` an isometry onto the odd part. The second
quantisation of the spinor representation of `SL(2, ℝ)` restricts to the odd part. Pulled back to
the universal covering group of the Möbius group it makes the odd part a Möbius covariant sector of
the net of the even algebras, with trace-class heat and conformal weight `1 / 2`.

## Main results

* `CftAnyons.exists_isMobiusSector_majoranaOdd`: the sector, its heat and its weight.

## Implementation notes

The weight spaces are computed for any representation of the covering group whose rotations are
diagonal in a Hilbert basis: the weight space of `a` is spanned by the basis vectors of energy `a`.
If the partition function of the energies is finite, then only finitely many energies are `a`.
-/

@[expose] public section

open ContinuousLinearMap Submodule

namespace CftAnyons

open mobiusCover

local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

section weights

variable {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {V : mobiusCover →* unitary (K →L[ℂ] K)} {b : HilbertBasis ι ℂ K} {E : ι → ℝ}

/-- A vector of weight `a` is orthogonal to the eigenvectors of the rotations with another
energy. -/
private theorem inner_eq_zero_of_mem_coverWeightSpace
    (hV : ∀ x i, (V (rot x) : K →L[ℂ] K) (b i) =
      Complex.exp (2 * Real.pi * E i * x * Complex.I) • b i)
    {a : ℝ} {ξ : K} (hξ : ξ ∈ coverWeightSpace V a) {i : ι} (hi : E i ≠ a) :
    inner ℂ (b i) ξ = 0 := by
  have hne : (a : ℂ) - E i ≠ 0 := by
    rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact sub_ne_zero.mpr hi.symm
  have h := inner_map_map_of_mem_unitary (V (rot (1 / (2 * (a - E i))))).2 (b i) ξ
  rw [hV, hξ, inner_smul_left, inner_smul_right, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add,
    show (starRingEnd ℂ) (2 * Real.pi * E i * ((1 / (2 * (a - E i)) : ℝ) : ℂ) * Complex.I) +
      2 * Real.pi * a * ((1 / (2 * (a - E i)) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        push_cast
        field_simp
        ring, Complex.exp_pi_mul_I, neg_one_mul] at h
  exact self_eq_neg.mp h.symm

/-- The weight space of `a` is spanned by the eigenvectors of energy `a`, if these are finitely
many. -/
private theorem coverWeightSpace_eq_span
    (hV : ∀ x i, (V (rot x) : K →L[ℂ] K) (b i) =
      Complex.exp (2 * Real.pi * E i * x * Complex.I) • b i)
    (a : ℝ) [Finite {i // E i = a}] :
    coverWeightSpace V a = span ℂ (Set.range fun i : {i // E i = a} ↦ b i) := by
  refine le_antisymm (fun ξ hξ ↦ ?_) (span_le.mpr ?_)
  · have hs : {i | E i = a}.Finite := Set.toFinite _
    have h : HasSum (fun i ↦ b.repr ξ i • b i) (∑ i ∈ hs.toFinset, b.repr ξ i • b i) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ by
        rw [b.repr_apply_apply, inner_eq_zero_of_mem_coverWeightSpace hV hξ
          (by simpa using hi), zero_smul]
    rw [(b.hasSum_repr ξ).unique h]
    exact sum_mem fun i hi ↦ smul_mem _ _ (subset_span ⟨⟨i, by simpa using hi⟩, rfl⟩)
  · rintro _ ⟨⟨i, rfl⟩, rfl⟩
    exact fun x ↦ hV x i

/-- If the partition function is finite at one parameter, then every energy has finite
multiplicity. -/
private theorem finite_fiber {t : ℝ} (hs : Summable fun i ↦ Real.exp (-(t * E i))) (a : ℝ) :
    Finite {i // E i = a} := by
  by_contra h
  rw [not_finite_iff_infinite] at h
  have h' : Summable fun _ : {i // E i = a} ↦ Real.exp (-(t * a)) :=
    (hs.comp_injective Subtype.val_injective).congr fun i ↦ by rw [Function.comp_apply, i.2]
  exact (Real.exp_pos _).ne' (tendsto_nhds_unique tendsto_const_nhds h'.tendsto_cofinite_zero)

/-- Rotations that are diagonal with a finite partition function have trace-class heat. -/
private theorem hasTraceClassHeat_of_hilbertBasis
    (hV : ∀ x i, (V (rot x) : K →L[ℂ] K) (b i) =
      Complex.exp (2 * Real.pi * E i * x * Complex.I) • b i)
    (hs : ∀ t : ℝ, 0 < t → Summable fun i ↦ Real.exp (-(t * E i))) : HasTraceClassHeat V := by
  have hfin := finite_fiber (hs 1 one_pos)
  refine ⟨fun a ↦ ?_, fun t ht ↦ ?_⟩
  · rw [coverWeightSpace_eq_span hV]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  · refine ((Equiv.sigmaFiberEquiv E).summable_iff.mpr (hs t ht)).sigma.congr fun a ↦ ?_
    have hli : LinearIndependent ℂ fun i : {i // E i = a} ↦ b i :=
      b.orthonormal.linearIndependent.comp _ Subtype.val_injective
    rw [coverWeightSpace_eq_span hV, Module.finrank_eq_nat_card_basis (Module.Basis.span hli),
      ← nsmul_eq_mul, ← tsum_const]
    exact tsum_congr fun i ↦ by
      change Real.exp (-(t * E i)) = _
      rw [i.2]

/-- A weight space is not zero if and only if the weight is an energy. -/
private theorem coverWeightSpace_ne_bot_iff
    (hV : ∀ x i, (V (rot x) : K →L[ℂ] K) (b i) =
      Complex.exp (2 * Real.pi * E i * x * Complex.I) • b i)
    {a : ℝ} : coverWeightSpace V a ≠ ⊥ ↔ ∃ i, E i = a := by
  refine ⟨fun h ↦ by_contra fun hi ↦ h (eq_bot_iff.mpr fun ξ hξ ↦
    b.eq_zero_of_inner_eq_zero fun i ↦
      inner_eq_zero_of_mem_coverWeightSpace hV hξ fun h' ↦ hi ⟨i, h'⟩), ?_⟩
  rintro ⟨i, rfl⟩ h
  have hi : b i ∈ coverWeightSpace V (E i) := fun x ↦ hV x i
  exact b.orthonormal.ne_zero i ((mem_bot ℂ).mp (h ▸ hi))

end weights

section general

variable {h F H K : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {j₁ : K →ₗᵢ[ℂ] F}

/-- Let `ρ` and `σ` be unitarily equivalent to the identity on the even algebra of `S` and on its
image under the conjugation by `U`. If `v` intertwines `ρ` and `σ ∘ Ad U` on the generators, then it
does so on the whole algebra: the equivalences turn `v` into an operator of the commutant. -/
private theorem intertwine_of_generators (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {S : Set h}
    {ρ σ : (H →L[ℂ] H) → (K →L[ℂ] K)} (U : unitary (H →L[ℂ] H)) (v : K →L[ℂ] K)
    {Y Y' : K ≃ₗᵢ[ℂ] H} (hY : ∀ a ∈ evenAlgebra c j S, ∀ ξ, Y (ρ a ξ) = a (Y ξ))
    (hY' : ∀ a ∈ evenAlgebra c j S, ∀ ξ, Y' (σ ((U : H →L[ℂ] H) * a * star (U : H →L[ℂ] H)) ξ) =
      ((U : H →L[ℂ] H) * a * star (U : H →L[ℂ] H)) (Y' ξ))
    (hgen : ∀ f ∈ S, ∀ g ∈ S, ∀ a : H →L[ℂ] H,
      a = adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap →
        ∀ ξ, v (ρ a ξ) = σ ((U : H →L[ℂ] H) * a * star (U : H →L[ℂ] H)) (v ξ)) :
    ∀ a ∈ evenAlgebra c j S, ∀ ξ,
      v (ρ a ξ) = σ ((U : H →L[ℂ] H) * a * star (U : H →L[ℂ] H)) (v ξ) := by
  have hU (x : H) : star (U : H →L[ℂ] H) ((U : H →L[ℂ] H) x) = x :=
    DFunLike.congr_fun (Unitary.coe_star_mul_self U) x
  have hU' : Function.Injective (star (U : H →L[ℂ] H) : H →L[ℂ] H) := fun x y hxy ↦ by
    have h (z : H) : (U : H →L[ℂ] H) (star (U : H →L[ℂ] H) z) = z :=
      DFunLike.congr_fun (Unitary.coe_mul_star_self U) z
    rw [← h x, hxy, h]
  let Z : H →L[ℂ] H := star (U : H →L[ℂ] H) ∘L (Y' : K →L[ℂ] H) ∘L v ∘L (Y.symm : H →L[ℂ] K)
  have hZ (ξ : K) : Z (Y ξ) = star (U : H →L[ℂ] H) (Y' (v ξ)) :=
    congrArg (fun η ↦ star (U : H →L[ℂ] H) (Y' (v η))) (Y.symm_apply_apply ξ)
  have hl {a : H →L[ℂ] H} (ha : a ∈ evenAlgebra c j S) (ξ : K) :
      Z (a (Y ξ)) = star (U : H →L[ℂ] H) (Y' (v (ρ a ξ))) := by rw [← hY a ha, hZ]
  have hr {a : H →L[ℂ] H} (ha : a ∈ evenAlgebra c j S) (ξ : K) : a (Z (Y ξ)) =
      star (U : H →L[ℂ] H) (Y' (σ ((U : H →L[ℂ] H) * a * star (U : H →L[ℂ] H)) (v ξ))) := by
    rw [hY' a ha, hZ]
    exact (hU _).symm
  have hmem : Z ∈ (evenAlgebra c j S).commutant := by
    refine (mem_evenAlgebra_commutant_iff hc (hj.apply_mem_range hc) S Z).mpr
      fun f hf g hg x ↦ ?_
    obtain ⟨ξ, rfl⟩ := Y.surjective x
    have ha := generator_mem_evenAlgebra c j hf hg
    rw [← apply_adjoint_generator (hj.apply_mem_range hc)]
    exact congrArg j ((hr ha ξ).trans ((congrArg (fun η ↦ star (U : H →L[ℂ] H) (Y' η))
      (hgen f hf g hg _ rfl ξ).symm).trans (hl ha ξ).symm))
  intro a ha ξ
  refine Y'.injective (hU' ?_)
  rw [← hl ha, ← hr ha]
  exact (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hmem a ha) (Y ξ)).symm

/-- Let `ρ` and `σ` restrict the products of two fields in `S` and in `T` to the range of `j₁`. A
unitary `W` that maps the fields of `S` to fields of `T` intertwines the two on the generators. -/
private theorem covariant_generators (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {S T : Set h}
    {ρ σ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hρ : ∀ f ∈ S, ∀ g ∈ S, ∀ x, j₁ (ρ (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L
      j.toContinuousLinearMap) x) = c f (c g (j₁ x)))
    (hσ : ∀ f ∈ T, ∀ g ∈ T, ∀ x, j₁ (σ (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L
      j.toContinuousLinearMap) x) = c f (c g (j₁ x)))
    {r : h → h} {W : F →L[ℂ] F} (hr : ∀ x ∈ S, r x ∈ T) (hWc : ∀ f, W * c f = c (r f) * W)
    {U : unitary (H →L[ℂ] H)} (hU : ∀ x, j ((U : H →L[ℂ] H) x) = W (j x)) {v : K →L[ℂ] K}
    (hv : ∀ ξ, j₁ (v ξ) = W (j₁ ξ)) {f g : h} (hf : f ∈ S) (hg : g ∈ S) {a : H →L[ℂ] H}
    (ha : a = adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) (ξ : K) :
    v (ρ a ξ) = σ ((U : H →L[ℂ] H) * a * star (U : H →L[ℂ] H)) (v ξ) := by
  have hWc' (f x) : W (c f x) = c (r f) (W x) := DFunLike.congr_fun (hWc f) x
  have hgen (f g x) := apply_adjoint_generator (hj.apply_mem_range hc) f g x
  have hb : (U : H →L[ℂ] H) * a * star (U : H →L[ℂ] H) =
      adjoint j.toContinuousLinearMap ∘L (c (r f) * c (r g)) ∘L j.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x ↦ j.injective (Eq.trans ?_ (hgen (r f) (r g) x).symm)
    have hx : (U : H →L[ℂ] H) (star (U : H →L[ℂ] H) x) = x :=
      DFunLike.congr_fun (Unitary.coe_mul_star_self U) x
    subst ha
    refine (hU _).trans ((congrArg W (hgen f g _)).trans ?_)
    rw [hWc', hWc', ← hU]
    exact congrArg (fun y ↦ c (r f) (c (r g) (j y))) hx
  refine j₁.injective ?_
  rw [hb, hσ _ (hr f hf) _ (hr g hg), hv, ha, hρ f hf g hg, hWc', hWc', hv]

/-- A representation by unitaries that fix the vacuum, map fields to fields and commute with one
such unitary that maps `c f` to `-c f` restricts to the odd part. -/
private theorem exists_restrict_odd [CompleteSpace K] {G : Type*} [Group G] (hc : IsFockRep c Ω)
    (hj : IsEvenPart c Ω j)
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {P : F →L[ℂ] F} (hP : P Ω = Ω) {p : h → h} (hp : ∀ f, p f = -f)
    (hPp : ∀ f, P * c f = c (p f) * P) (W : G →* unitary (F →L[ℂ] F)) (hPW : ∀ g, Commute P (W g)) :
    ∃ V : G →* unitary (K →L[ℂ] K),
      ∀ g ξ, j₁ ((V g : K →L[ℂ] K) ξ) = (W g : F →L[ℂ] F) (j₁ ξ) := by
  have hPc (f : h) : P * c f = -(c f * P) := by rw [hPp, hp, map_neg, neg_mul]
  have hodd (y : F) : y ∈ Set.range j₁ ↔ P y = -y := by
    rw [← (hc.mem_range_iff hj hP hPc y).2, ← hj₁]
    rfl
  obtain ⟨V, hV⟩ := j₁.exists_monoidHom_apply_eq
    ((Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := F)).toMonoidHom.comp W) fun g x ↦
      (hodd _).mpr <| (DFunLike.congr_fun (hPW g).eq (j₁ x)).trans <| by
        change (W g : F →L[ℂ] F) (P (j₁ x)) = -(W g : F →L[ℂ] F) (j₁ x)
        rw [(hodd _).mp ⟨x, rfl⟩, map_neg]
  exact ⟨(Unitary.linearIsometryEquiv (𝕜 := ℂ) (H := K)).symm.toMonoidHom.comp V, hV⟩

omit [CompleteSpace F] [CompleteSpace H] in
/-- The vectors of the occupation basis with an odd number of elements are a Hilbert basis of the
odd part. -/
private theorem exists_odd_basis [CompleteSpace K] {ι : Type*} (b : HilbertBasis (Finset ι) ℂ F)
    (hb : ∀ S : Finset ι, (Even S.card → b S ∈ Set.range j) ∧
      (¬ Even S.card → b S ∈ (LinearMap.range j.toLinearMap)ᗮ))
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ) :
    ∃ b' : HilbertBasis {S : Finset ι // ¬ Even S.card} ℂ K, ∀ S, j₁ (b' S) = b S := by
  have hv (S : {S : Finset ι // ¬ Even S.card}) : ∃ v, j₁ v = b S := by
    have h := (hb S).2 S.2
    rwa [← hj₁] at h
  choose v hv using hv
  have ho : Orthonormal ℂ v := by
    rw [← j₁.orthonormal_comp_iff]
    exact (funext hv : j₁ ∘ v = _) ▸ b.orthonormal.comp _ Subtype.val_injective
  obtain ⟨b', hb'⟩ := ho.exists_hilbertBasis fun x hx ↦ by
    refine j₁.injective ((b.eq_zero_of_inner_eq_zero fun S ↦ ?_).trans (map_zero j₁).symm)
    by_cases hS : Even S.card
    · have hx' : j₁ x ∈ (LinearMap.range j.toLinearMap)ᗮ := hj₁ ▸ ⟨x, rfl⟩
      exact inner_right_of_mem_orthogonal ((hb S).1 hS) hx'
    · rw [← hv ⟨S, hS⟩, j₁.inner_map_map, hx]
  exact ⟨b', fun S ↦ hb' ▸ hv S⟩

end general

variable {F H K : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {j₁ : K →ₗᵢ[ℂ] F}

/-- The second quantisation `W` of the spinor representation `r`, pulled back to the covering group,
and its restriction `V` to the odd part. `V` is strongly continuous, and its rotations are diagonal
in a Hilbert basis indexed by the finite sets with an odd number of elements. -/
private theorem exists_odd_representation (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ) :
    ∃ (r : mobiusCover → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (W : mobiusCover → F →L[ℂ] F) (V : mobiusCover →* unitary (K →L[ℂ] K))
      (b : HilbertBasis {S : Finset ℕ // ¬ Even S.card} ℂ K),
      (∀ (p : mobiusCover) (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        r p x ∈ majoranaSpace ((fun q ↦ toMobius p • q) '' S) ↔ x ∈ majoranaSpace S) ∧
      (∀ (x : ℝ) (n : ℕ), r (rot x) (lp.single 2 n 1) =
        Complex.exp ((n + 1 / 2) * (2 * Real.pi * x) * Complex.I) • lp.single 2 n 1) ∧
      (∀ p, W p Ω = Ω) ∧ (∀ p f, W p * c f = c (r p f) * W p) ∧
      (∀ p ξ, j₁ ((V p : K →L[ℂ] K) ξ) = W p (j₁ ξ)) ∧
      (∀ ξ, Continuous fun p ↦ (V p : K →L[ℂ] K) ξ) ∧
      ∀ x S, (V (rot x) : K →L[ℂ] K) (b S) = Complex.exp
        (2 * Real.pi * (∑ n ∈ S.1, ((n : ℝ) + 1 / 2) : ℝ) * x * Complex.I) • b S := by
  obtain ⟨u, hneg, hcont, hsupp, hrot⟩ := exists_spinor_mobius
  obtain ⟨Γ, hΓ, hΓc⟩ := IsFockRep.exists_unitary.{0, _, 0} hc
  let m : mobiusCover →* Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    (MonoidHom.fst _ _).comp mobiusCover.subtype
  have hm : Continuous m := by
    have hd : Continuous fun p : mobiusCover ↦ (m p, (p.1.2 : CircleDeg1Lift) 0) :=
      continuous_induced_dom
    have h₁ := continuous_fst.comp hd
    exact h₁
  obtain ⟨V, hV⟩ := exists_restrict_odd hc hj hj₁ (P := Γ (u (-1))) (hΓ _).1
    (DFunLike.congr_fun hneg) (hΓ _).2 ((Γ.comp u).comp m) fun p ↦
      congrArg Subtype.val (((Commute.neg_one_left (m p)).map u).map Γ).eq
  obtain ⟨B, -, hBj, hBu⟩ := hc.exists_occupation_basis (ell2Basis ℕ)
  obtain ⟨b, hb⟩ := exists_odd_basis B (hBj j hj) hj₁
  have hr (x : ℝ) (n : ℕ) : (u (m (rot x)) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (lp.single 2 n 1) =
        Complex.exp ((n + 1 / 2) * (2 * Real.pi * x) * Complex.I) • lp.single 2 n 1 := by
    have h := hrot (2 * Real.pi * x) (m (rot x))
      (by rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring]; rfl) n
    simpa using h
  refine ⟨fun p ↦ u (m p), fun p ↦ Γ (u (m p)), V, b, fun p ↦ hsupp (m p), hr, fun p ↦ (hΓ _).1,
    fun p ↦ (hΓ _).2, hV, fun ξ ↦ ?_, fun x S ↦ j₁.injective ?_⟩
  · exact j₁.isometry.comp_continuous_iff.mp <|
      (hΓc (fun p ↦ u (m p)) (fun f ↦ (hcont f).comp hm) (j₁ ξ)).congr fun p ↦ (hV p ξ).symm
  · rw [hV, hb, map_smul, hb]
    refine (hBu (u (m (rot x)) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).toLinearMap _ _
      (fun n ↦ by rw [ell2Basis_apply]; exact hr x n) (hΓ _).1 (hΓ _).2 S).trans ?_
    rw [← Complex.exp_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- The odd part of the real free fermion is a Möbius covariant sector of conformal weight `1 / 2`.
Let `(c, Ω)` be a Fock representation of `ℓ²(ℕ)`, `j` an even part and `j₁` an isometry of `K` onto
the odd part. Let `A` be a local Möbius-covariant net whose algebras are the even algebras of the
arcs. Suppose that the operator of a Möbius map `m` in its representation is the restriction of
every `W` that fixes the vacuum and intertwines the field with a one-particle operator `r` that maps
exactly the vectors localised in `S` to vectors localised in `m S`, for all `S`. Then there are maps
`π` of the operators on `H` to those on `K`, one for every proper arc, and a representation `V` of
the universal covering group of the Möbius group on `K`, such that `(π, V)` is an irreducible Möbius
covariant sector of `A` with positive energy, `V` has trace-class heat, and the least weight of `V`
is `1 / 2`. On the generators the representation is the restriction of the products of two fields.
Nothing is said here on inequivalence to the vacuum: that is
`CftAnyons.eq_zero_of_intertwines_majoranaOdd`, `module: majorana-odd-sector.intertwiner`.
`module: majorana-odd-weight.odd` -/
theorem exists_isMobiusSector_majoranaOdd {F H K : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    (hU : ∀ (m : PSL) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        r x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (V : mobiusCover →* unitary (K →L[ℂ] K)),
      A.IsMobiusSector π V ∧ HasTraceClassHeat V ∧ HasConformalWeight V (1 / 2) ∧
      ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
        ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x,
          j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
            c f (c g (j₁ x)) := by
  obtain ⟨r, W, V, b, hsupp, hr, hWΩ, hWc, hV, hcont, hVb⟩ :=
    exists_odd_representation hc hj hj₁
  have hUW (p : mobiusCover) := hU (toMobius p) (r p) (W p) (hsupp p) (hWΩ p) (hWc p)
  obtain ⟨π, _, _, _, hsec, -, -, hπ⟩ := exists_isCovariantSector_majoranaOdd hc hj hj₁
    (A := A.toCircleNet) hA (R := fun x ↦ A.U (toMobius (rot x))) fun x s T hs hT hTc ↦ by
      obtain rfl : s = r (rot x) := (ell2Basis ℕ).ext_clm fun n ↦ by
        rw [ell2Basis_apply, hs, hr]
      exact hU _ _ T (hsupp _) hT hTc
  have hle (S : {S : Finset ℕ // ¬ Even S.card}) :
      (1 / 2 : ℝ) ≤ ∑ n ∈ S.1, ((n : ℝ) + 1 / 2) := by
    obtain ⟨n, hn⟩ : S.1.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h ↦ S.2 (by simp [h])
    exact le_trans (by linarith [n.cast_nonneg (α := ℝ)])
      (Finset.single_le_sum (f := fun n : ℕ ↦ (n : ℝ) + 1 / 2) (fun _ _ ↦ by positivity) hn)
  have hweight {a : ℝ} (ha : coverWeightSpace V a ≠ ⊥) : 1 / 2 ≤ a := by
    obtain ⟨S, rfl⟩ := (coverWeightSpace_ne_bot_iff hVb).mp ha
    exact hle S
  refine ⟨π, V, { hsec with
    continuous := hcont
    covariant := fun p I a ha ↦ ?_
    positiveEnergy := fun a ha ↦ by_contra fun h ↦ by linarith [hweight h] },
    hasTraceClassHeat_of_hilbertBasis hVb fun t ht ↦
      (summable_exp_neg_sum_half_integer ht).comp_injective Subtype.val_injective,
    ⟨(coverWeightSpace_ne_bot_iff hVb).mpr ⟨⟨{0}, by simp⟩, by simp⟩, fun a ha ↦ hweight ha⟩, hπ⟩
  have hmem {a : H →L[ℂ] H} := A.mem_algebras_iff_conj_mem (toMobius p) I a
  rw [hA] at ha
  obtain ⟨Y, hY⟩ := hsec.localisable I
  obtain ⟨Y', hY'⟩ := hsec.localisable (toMobius p • I)
  have key := intertwine_of_generators hc hj (A.U (toMobius p)) (V p) (ρ := π I)
    (σ := π (toMobius p • I)) (fun a ha ↦ hY a (hA I ▸ ha))
    (fun a ha ↦ hY' _ (hmem.mp (hA I ▸ ha)))
    (fun f hf g hg a ha ↦ covariant_generators hc hj (hπ I)
      (hπ (toMobius p • I))
      (fun x hx ↦ by rw [coe_mobius_smul_arc]; exact (hsupp p _ x).mpr hx)
      (hWc p) (hUW p) (hV p) hf hg ha) a ha
  refine ContinuousLinearMap.ext fun ξ ↦ (key _).trans (congrArg _ ?_)
  exact DFunLike.congr_fun (Unitary.coe_mul_star_self (V p)) ξ

end CftAnyons
