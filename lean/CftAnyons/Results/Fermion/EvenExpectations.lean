/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FiniteIndex
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.Defs.TypeIFactor
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.EvenDuality
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.GradedTensorFock
import CftAnyons.Results.Fermion.ShaleStinespring
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Two averages with constant one half, and a finite index bound

Let `(c, Ω)` be a Fock representation, `j` an even part and `V`, `W` two real orthogonal sets of
one-particle vectors with unit vectors `f₀ ∈ V`, `g₀ ∈ W`.

* The average over `w = j† (c f₀) (c g₀) j` maps the common commutant of the even algebras of `V`
  and `W` onto the commutant of the even algebra of `V ∪ W`.
* If a real-linear isometry `R : h → h ⊕ h` with square summable defect puts `V` and `W` into
  different summands, then the parity of one summand gives a self-adjoint unitary `v` on `H`, and
  the average over `v` maps the even algebra of `V ∪ W` onto the von Neumann algebra that the even
  algebras of `V` and `W` generate.

Both averages are normal conditional expectations that dominate one half of the identity. Even
duality composes them.

## Main results

* `CftAnyons.isNormalExpectation_average`: the average over a unitary as a normal expectation.
* `CftAnyons.exists_isNormalExpectation_gap`, `CftAnyons.exists_isNormalExpectation_sum`: the two
  averages.
* `CftAnyons.IsNormalExpectation.comp`: composition of normal expectations.
* `CftAnyons.exists_isNormalExpectation_evenAlgebra`: the bound `1/4` for four subspaces.
-/

@[expose] public section

open ContinuousLinearMap
open ClosedSubmodule

namespace CftAnyons

/-! ### Expectations -/

section expectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The average `x ↦ (x + w x w†) / 2` over an operator `w` with `w w† = 1` in the commutant of `N`
is a normal conditional expectation of `M` onto `N` if it maps `M` into `N`. It dominates one half
of the identity. `db: normal-expectation` -/
theorem isNormalExpectation_average {N M : VonNeumannAlgebra H} (hNM : N ≤ M) {w : H →L[ℂ] H}
    (hw : w * star w = 1) (hwN : ∀ b ∈ N, w * b = b * w)
    (hE : ∀ x ∈ M, (2⁻¹ : ℂ) • (x + w * x * star w) ∈ N) :
    IsNormalExpectation N M (fun x ↦ (2⁻¹ : ℂ) • (x + w * x * star w)) ∧
      ∀ x ∈ M, 0 ≤ x → (2⁻¹ : ℝ) • x ≤ (2⁻¹ : ℂ) • (x + w * x * star w) := by
  have hwN' (b) (hb : b ∈ N) : b * star w = star w * b := by
    simpa using congrArg star (hwN (star b) (star_mem hb))
  have hreal (y : H →L[ℂ] H) : (2⁻¹ : ℂ) • y = (2⁻¹ : ℝ) • y := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; simp
  have hpos (x : H →L[ℂ] H) (hx : 0 ≤ x) : 0 ≤ w * x * star w := star_right_conjugate_nonneg hx w
  have h2 (y : H →L[ℂ] H) : (2⁻¹ : ℂ) • (y + y) = y := by
    rw [← two_smul ℂ y, smul_smul]; norm_num
  refine ⟨⟨hNM, hE, fun x _ y _ ↦ ?_, fun z x _ ↦ ?_, fun x _ ↦ ?_, fun x _ hx ↦ ?_, fun b hb ↦ ?_,
    fun b hb x _ d hd ↦ ?_, ?_⟩, fun x _ hx ↦ ?_⟩
  · rw [mul_add, add_mul, ← smul_add]
    congr 1
    abel
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm]
  · simp [mul_assoc]
  · rw [hreal]
    exact smul_nonneg (by norm_num) (add_nonneg hx (hpos x hx))
  · rw [hwN b hb, mul_assoc, hw, mul_one, h2]
  · have : w * (b * x * d) * star w = b * (w * x * star w) * d := by
      calc w * (b * x * d) * star w = (w * b) * x * (d * star w) := by simp only [mul_assoc]
        _ = _ := by rw [hwN b hb, hwN' d hd]; simp only [mul_assoc]
    rw [this, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  · refine fun r ↦ Continuous.continuousOn ?_
    refine PointwiseConvergenceCLM.continuous_of_continuous_eval fun ξ ↦ ?_
    have h (η : H) : Continuous fun X : H →Lₚₜ[ℂ] H ↦ X η := continuous_eval_const η
    exact ((h ξ).add (w.continuous.comp (h (star w ξ)))).const_smul (2⁻¹ : ℂ)
  · rw [hreal]
    exact smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (hpos x hx)) (by norm_num)

/-- A normal expectation is bounded. -/
private theorem IsNormalExpectation.norm_le {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {x : H →L[ℂ] H} (hx : x ∈ M) :
    ‖E x‖ ≤ 2 * ‖x‖ := by
  have h1 : E 1 = 1 := hE.of_mem 1 (one_mem N)
  have hneg (y) (hy : y ∈ M) : E (-y) = -E y := by simpa using hE.map_smul (-1) y hy
  have hcoe (r : ℝ) : algebraMap ℝ (H →L[ℂ] H) r = (r : ℂ) • 1 := by
    rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have hr (r : ℝ) : (r : ℂ) • (1 : H →L[ℂ] H) ∈ M := M.smul_mem (one_mem M) _
  -- the bound for a self-adjoint element
  have hsa (y) (hy : y ∈ M) (hys : IsSelfAdjoint y) : ‖E y‖ ≤ ‖y‖ := by
    have hup (z) (hz : z ∈ M) (hzs : IsSelfAdjoint z) : E z ≤ (‖z‖ : ℂ) • 1 := by
      have h := hE.nonneg ((‖z‖ : ℂ) • 1 + -z) (add_mem (hr _) (neg_mem hz)) (by
        rw [← sub_eq_add_neg, sub_nonneg, ← hcoe]; exact hzs.le_algebraMap_norm_self)
      rwa [hE.map_add _ (hr _) _ (neg_mem hz), hE.map_smul _ _ (one_mem M), h1, hneg _ hz,
        ← sub_eq_add_neg, sub_nonneg] at h
    have hlow : -((‖y‖ : ℂ) • 1) ≤ E y := by
      have := hup (-y) (neg_mem hy) hys.neg
      rwa [hneg _ hy, norm_neg, neg_le] at this
    have hn : ‖(‖y‖ : ℂ) • (1 : H →L[ℂ] H)‖ ≤ ‖y‖ := by
      rw [norm_smul, Complex.norm_real, norm_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) norm_id_le
    have hEs : IsSelfAdjoint (E y) := by
      rw [IsSelfAdjoint, ← hE.map_star y hy, hys.star_eq]
    refine (hEs.norm_le_max_of_le_of_le hlow (hup y hy hys)).trans ?_
    rw [norm_neg, max_self]
    exact hn
  have hre : (realPart x : H →L[ℂ] H) ∈ M := by
    rw [realPart_apply_coe, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact M.smul_mem (add_mem hx (star_mem hx)) _
  have him : (imaginaryPart x : H →L[ℂ] H) ∈ M := by
    rw [imaginaryPart_apply_coe, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact M.smul_mem (M.smul_mem (sub_mem hx (star_mem hx)) _) _
  calc ‖E x‖ = ‖E (realPart x) + Complex.I • E (imaginaryPart x)‖ := by
        rw [← hE.map_smul _ _ him, ← hE.map_add _ hre _ (M.smul_mem him _),
          realPart_add_I_smul_imaginaryPart]
    _ ≤ ‖x‖ + ‖x‖ := (norm_add_le _ _).trans (add_le_add
        ((hsa _ hre (realPart x).2).trans (realPart.norm_le x))
        ((norm_smul _ _).trans_le (by
          rw [Complex.norm_I, one_mul]
          exact (hsa _ him (imaginaryPart x).2).trans (imaginaryPart.norm_le x))))
    _ = 2 * ‖x‖ := (two_mul _).symm

/-- Normal conditional expectations compose, and their lower bounds multiply.
`module: even-expectations.compose` -/
theorem IsNormalExpectation.comp {N P M : VonNeumannAlgebra H}
    {E₁ E₂ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (h₁ : IsNormalExpectation P M E₁) (h₂ : IsNormalExpectation N P E₂) {a b : ℝ} (hb : 0 ≤ b)
    (hE₁ : ∀ x ∈ M, 0 ≤ x → a • x ≤ E₁ x) (hE₂ : ∀ x ∈ P, 0 ≤ x → b • x ≤ E₂ x) :
    IsNormalExpectation N M (E₂ ∘ E₁) ∧ ∀ x ∈ M, 0 ≤ x → (a * b) • x ≤ E₂ (E₁ x) where
  left :=
    { le := h₂.le.trans h₁.le
      mem x hx := h₂.mem _ (h₁.mem x hx)
      map_add x hx y hy := by
        simp only [Function.comp_apply]
        rw [h₁.map_add x hx y hy, h₂.map_add _ (h₁.mem x hx) _ (h₁.mem y hy)]
      map_smul z x hx := by
        simp only [Function.comp_apply]
        rw [h₁.map_smul z x hx, h₂.map_smul z _ (h₁.mem x hx)]
      map_star x hx := by
        simp only [Function.comp_apply]
        rw [h₁.map_star x hx, h₂.map_star _ (h₁.mem x hx)]
      nonneg x hx hx₀ := h₂.nonneg _ (h₁.mem x hx) (h₁.nonneg x hx hx₀)
      of_mem d hd := by
        simp only [Function.comp_apply]
        rw [h₁.of_mem d (h₂.le hd), h₂.of_mem d hd]
      bimodule d hd x hx d' hd' := by
        simp only [Function.comp_apply]
        rw [h₁.bimodule d (h₂.le hd) x hx d' (h₂.le hd'), h₂.bimodule d hd _ (h₁.mem x hx) d' hd']
      normal := h₂.normal.comp h₁.normal fun r ↦ ⟨2 * r, fun x hx hr ↦
        ⟨h₁.mem x hx, (h₁.norm_le hx).trans (by gcongr)⟩⟩ }
  right x hx hx₀ := by
    refine le_trans ?_ (hE₂ _ (h₁.mem x hx) (h₁.nonneg x hx hx₀))
    rw [mul_comm, mul_smul]
    exact smul_le_smul_of_nonneg_left (hE₁ x hx hx₀) hb

/-- Let conjugation by the skew-adjoint unitary `w` preserve `M`, with fixed points `L`, and let
`v ∈ M` be a self-adjoint unitary that anticommutes with `w`. Then the average over `v` maps the
commutant of `L` into the commutant of `M`. -/
private theorem average_mem_commutant {L M : VonNeumannAlgebra H} {v w : H →L[ℂ] H}
    (hle : L ≤ M) (hw₂ : w * w = -1) (hconj : ∀ x ∈ M, w * x * w ∈ M)
    (hcomm : ∀ x ∈ L, w * x = x * w) (hmem : ∀ x ∈ M, w * x = x * w → x ∈ L)
    (hv : v ∈ M) (hv₂ : v * v = 1) (hvw : v * w = -(w * v)) {x : H →L[ℂ] H}
    (hx : x ∈ L.commutant) : (2⁻¹ : ℂ) • (x + v * x * v) ∈ M.commutant := by
  have hx' := VonNeumannAlgebra.mem_commutant_iff.mp hx
  have hw₂' (a) : w * (w * a) = -a := by rw [← mul_assoc, hw₂, neg_one_mul]
  have hv₂' (a) : v * (v * a) = a := by rw [← mul_assoc, hv₂, one_mul]
  have hvw' (a) : v * (w * a) = -(w * (v * a)) := by
    rw [← mul_assoc, hvw, neg_mul, mul_assoc]
  obtain ⟨e, he⟩ : ∃ e, e = x + v * x * v := ⟨_, rfl⟩
  have hev : e * v = v * e := by
    rw [he]; simp only [mul_add, add_mul, mul_assoc, hv₂, hv₂', mul_one]; abel
  -- the average commutes with `L`, since conjugation by `v` preserves `L`
  have hem (m) (hm : m ∈ L) : m * e = e * m := by
    have hvm : v * m * v ∈ L := by
      refine hmem _ (mul_mem (mul_mem hv (hle hm)) hv) ?_
      calc w * (v * m * v) = -(v * (w * m) * v) := by
            simp only [mul_assoc, hvw', neg_mul, neg_neg]
        _ = v * m * v * w := by
            rw [hcomm m hm]; simp only [mul_assoc, hvw, mul_neg]
    have h := hx' _ hvm
    have : m * (v * x * v) = v * x * v * m := by
      calc m * (v * x * v) = v * ((v * m * v) * x) * v := by simp only [mul_assoc, hv₂']
        _ = v * x * v * m := by rw [h]; simp only [mul_assoc, hv₂, mul_one]
    rw [he, mul_add, add_mul, hx' m hm, this]
  have hee (m) (hm : m ∈ M) : m * e = e * m := by
    have h₁ : m - w * m * w ∈ L := by
      refine hmem _ (sub_mem hm (hconj m hm)) ?_
      simp only [mul_sub, sub_mul, mul_assoc, hw₂, hw₂', mul_neg, mul_one]
      abel
    have h₂ : (m + w * m * w) * v ∈ L := by
      refine hmem _ (mul_mem (add_mem hm (hconj m hm)) hv) ?_
      simp only [mul_add, add_mul, mul_assoc, hw₂', hvw, mul_neg]
      abel
    have h : m = (2⁻¹ : ℂ) • ((m - w * m * w) + (m + w * m * w) * v * v) := by
      rw [mul_assoc _ v v, hv₂, mul_one, sub_add_add_cancel, ← two_smul ℂ m, smul_smul]
      norm_num
    rw [h, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hem _ h₁, mul_assoc _ v e, ← hev,
      ← mul_assoc, hem _ h₂, mul_assoc e]
  rw [← he]
  exact M.commutant.smul_mem (VonNeumannAlgebra.mem_commutant_iff.mpr hee) _

end expectation

/-! ### Restriction to an invariant subspace -/

section restriction

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (j : H →ₗᵢ[ℂ] F)

/-- The compression `j† A j` of an operator. -/
private noncomputable def compress (A : F →L[ℂ] F) : H →L[ℂ] H :=
  adjoint j.toContinuousLinearMap ∘L A ∘L j.toContinuousLinearMap

private theorem compress_eq {A : F →L[ℂ] F} {X : H →L[ℂ] H} (h : ∀ x, A (j x) = j (X x)) :
    compress j A = X :=
  ContinuousLinearMap.ext fun x ↦ (congrArg (adjoint j.toContinuousLinearMap) (h x)).trans
    (DFunLike.congr_fun (j.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp j.norm_map) _)

variable {j}

private theorem apply_compress {A : F →L[ℂ] F} (hA : ∀ x, A (j x) ∈ Set.range j) (x : H) :
    j (compress j A x) = A (j x) := by
  choose y hy using hA
  have h := DFunLike.congr_fun
    (j.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp j.norm_map) (y x)
  change j (adjoint j.toContinuousLinearMap (A (j x))) = A (j x)
  rw [← hy x]
  exact congrArg j h

private theorem compress_mul (A : F →L[ℂ] F) {B : F →L[ℂ] F} (hB : ∀ x, B (j x) ∈ Set.range j) :
    compress j (A * B) = compress j A * compress j B :=
  ContinuousLinearMap.ext fun x ↦
    congrArg (fun y ↦ adjoint j.toContinuousLinearMap (A y)) (apply_compress hB x).symm

private theorem star_compress (A : F →L[ℂ] F) : star (compress j A) = compress j (star A) := by
  simp only [compress, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

private theorem compress_one : compress j 1 = 1 := compress_eq j fun _ ↦ rfl

private theorem compress_neg (A : F →L[ℂ] F) : compress j (-A) = -compress j A := by
  ext x; simp [compress]

end restriction

/-! ### The conjugation by the product of two fields -/

section fields

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

private theorem mem_commutant_iff_compress (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) {V : Set h}
    {T : H →L[ℂ] H} : T ∈ (evenAlgebra c j V).commutant ↔
      ∀ f ∈ V, ∀ g ∈ V, compress j (c f * c g) * T = T * compress j (c f * c g) := by
  rw [mem_evenAlgebra_commutant_iff hc (hj.apply_mem_range hc)]
  refine forall₄_congr fun f _ g _ ↦ ?_
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [← j.injective.eq_iff]
  exact (apply_compress (A := c f * c g) (hj.apply_mem_range hc f g) (T x)).symm ▸ Iff.rfl

private theorem mul_self_eq_one (hc : IsFockRep c Ω) {f : h} (hf : ‖f‖ = 1) : c f * c f = 1 := by
  simp [hc.mul_self, hf]

/-- Conjugation of a field operator by the field of a unit vector is a reflection. -/
private theorem conj_field (hc : IsFockRep c Ω) {p : h} (hp : ‖p‖ = 1) (f : h) :
    c p * c f * c p = -c (f - (2 * (inner ℂ p f).re) • p) := by
  rw [eq_sub_of_add_eq (hc.anticomm p f), sub_mul, mul_assoc, mul_self_eq_one hc hp, map_sub,
    map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp

variable {V W : Set h} {f₀ g₀ : h}

/-- The product of the two reflections of real orthogonal unit vectors preserves the real spans of
the two sets. -/
private theorem exists_conj_field (hc : IsFockRep c Ω)
    (hVW : ∀ f ∈ V, ∀ g ∈ W, (inner ℂ f g).re = 0) (hf₀ : f₀ ∈ V) (hg₀ : g₀ ∈ W)
    (hf : ‖f₀‖ = 1) (hg : ‖g₀‖ = 1) {Z : Set h} (hZ : Z = V ∨ Z = W) {f : h} (hfZ : f ∈ Z) :
    ∃ f' ∈ Submodule.span ℝ Z, c g₀ * (c f₀ * c f * c f₀) * c g₀ = c f' := by
  have hs {Z : Set h} {f p : h} (hf : f ∈ Z) (hp : p ∈ Z) (r : ℝ) :
      f - r • p ∈ Submodule.span ℝ Z :=
    sub_mem (Submodule.subset_span hf) (Submodule.smul_mem _ _ (Submodule.subset_span hp))
  have hre (x y : h) : (inner ℂ x y).re = (inner ℂ y x).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have h₀ : (inner ℂ g₀ f₀).re = 0 := by rw [hre, hVW f₀ hf₀ g₀ hg₀]
  rw [conj_field hc hf, mul_neg, neg_mul, conj_field hc hg, neg_neg]
  obtain rfl | rfl := hZ
  · have : (inner ℂ g₀ (f - (2 * (inner ℂ f₀ f).re) • f₀)).re = 0 := by
      rw [inner_sub_right, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, Complex.sub_re,
        hre g₀ f, hVW f hfZ g₀ hg₀]
      simp [h₀]
    rw [this, mul_zero, zero_smul, sub_zero]
    exact ⟨_, hs hfZ hf₀ _, rfl⟩
  · rw [hVW f₀ hf₀ f hfZ, mul_zero, zero_smul, sub_zero]
    exact ⟨_, hs hfZ hg₀ _, rfl⟩

/-- Let `f₀ ∈ V` and `g₀ ∈ W` be unit vectors from two real orthogonal sets. The operator
`w = j† (c f₀) (c g₀) j` is a skew-adjoint unitary, and conjugation by it preserves the commutants
of the even algebras of `V` and of `W`. Here `x ↦ w x w` is minus the conjugation, since `w† = -w`.
A step in the proof of `module: even-expectations.gap`. -/
theorem IsFockRep.mul_mul_mem_evenAlgebra_commutant (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hVW : ∀ f ∈ V, ∀ g ∈ W, (inner ℂ f g).re = 0) (hf₀ : f₀ ∈ V) (hg₀ : g₀ ∈ W)
    (hf : ‖f₀‖ = 1) (hg : ‖g₀‖ = 1) {w : H →L[ℂ] H}
    (hw : w = adjoint j.toContinuousLinearMap ∘L (c f₀ * c g₀) ∘L j.toContinuousLinearMap) :
    star w = -w ∧ w * w = -1 ∧ ∀ Z, Z = V ∨ Z = W → ∀ x ∈ (evenAlgebra c j Z).commutant,
      w * x * w ∈ (evenAlgebra c j Z).commutant := by
  change w = compress j (c f₀ * c g₀) at hw
  have hr (f g : h) (x : H) : (c f * c g) (j x) ∈ Set.range j := hj.apply_mem_range hc f g x
  have hanti : c g₀ * c f₀ = -(c f₀ * c g₀) := by
    have := hc.anticomm f₀ g₀
    rw [hVW f₀ hf₀ g₀ hg₀, mul_zero, Complex.ofReal_zero, zero_smul] at this
    exact eq_neg_of_add_eq_zero_right this
  have hstar : star w = -w := by
    rw [hw, star_compress, star_mul, (hc.isSelfAdjoint _).star_eq, (hc.isSelfAdjoint _).star_eq,
      hanti, compress_neg]
  have hstar' : compress j (c g₀ * c f₀) = -w := by rw [hanti, compress_neg, hw]
  have hsq : w * w = -1 := by
    have : compress j ((c g₀ * c f₀) * (c f₀ * c g₀)) = 1 := by
      rw [mul_assoc, ← mul_assoc (c f₀), mul_self_eq_one hc hf, one_mul, mul_self_eq_one hc hg,
        compress_one]
    rw [compress_mul _ (hr f₀ g₀), hstar', ← hw, neg_mul] at this
    exact neg_eq_iff_eq_neg.mp this
  refine ⟨hstar, hsq, fun Z hZ x hx ↦ (mem_commutant_iff_compress hc hj).mpr fun f hfZ g hgZ ↦ ?_⟩
  obtain ⟨f', hf', hff'⟩ := exists_conj_field hc hVW hf₀ hg₀ hf hg hZ hfZ
  obtain ⟨g', hg', hgg'⟩ := exists_conj_field hc hVW hf₀ hg₀ hf hg hZ hgZ
  -- conjugation by `w` maps the generator of `f`, `g` to the generator of the reflected vectors
  have hB : w * compress j (c f * c g) * w = -compress j (c f' * c g') := by
    have : c f' * c g' = (c g₀ * c f₀) * ((c f * c g) * (c f₀ * c g₀)) := by
      rw [← hff', ← hgg']
      calc _ = c g₀ * c f₀ * c f * (c f₀ * (c g₀ * c g₀) * c f₀) * c g * c f₀ * c g₀ := by
            simp only [mul_assoc]
        _ = _ := by
            rw [mul_self_eq_one hc hg, mul_one, mul_self_eq_one hc hf]
            simp only [mul_assoc, one_mul]
    have hinv (y : H) : ((c f * c g) * (c f₀ * c g₀)) (j y) ∈ Set.range j := by
      obtain ⟨z, hz⟩ := hr f₀ g₀ y
      rw [mul_apply_eq_comp (c f * c g), ← hz]
      exact hr f g z
    rw [this, compress_mul (c g₀ * c f₀) hinv, compress_mul (c f * c g) (hr f₀ g₀), hstar', ← hw,
      neg_mul, neg_neg, mul_assoc]
  have hmem : compress j (c f' * c g') ∈ evenAlgebra c j Z :=
    evenAlgebra_mono hc j (V := (Submodule.span ℝ Z : Set h)) subset_closure
      (generator_mem_evenAlgebra c j hf' hg')
  have hx' := VonNeumannAlgebra.mem_commutant_iff.mp hx _ hmem
  set b := compress j (c f * c g)
  have hwb : w * b * w * x = x * (w * b * w) := by rw [hB, neg_mul, mul_neg, hx']
  have hsq' (a) : w * (w * a) = -a := by rw [← mul_assoc, hsq, neg_one_mul]
  calc b * (w * x * w) = -(w * (w * b * w * x) * w) := by
        simp only [mul_assoc, hsq', neg_mul, neg_neg]
    _ = w * x * w * b := by
        rw [hwb]; simp only [mul_assoc, hsq, neg_neg, mul_neg, mul_one]

/-- The commutant of the even algebra of `V ∪ W` is the fixed point algebra of the conjugation by
`w` in the common commutant `M` of the even algebras of `V` and `W`. -/
private theorem mem_union_commutant_iff (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hf₀ : f₀ ∈ V) (hg₀ : g₀ ∈ W) (hf : ‖f₀‖ = 1) (hg : ‖g₀‖ = 1) {w : H →L[ℂ] H}
    (hw : w = compress j (c f₀ * c g₀)) {x : H →L[ℂ] H} :
    x ∈ (evenAlgebra c j (V ∪ W)).commutant ↔ (x ∈ (evenAlgebra c j V).commutant ∧
      x ∈ (evenAlgebra c j W).commutant) ∧ w * x = x * w := by
  have hr (f g : h) (x : H) : (c f * c g) (j x) ∈ Set.range j := hj.apply_mem_range hc f g x
  constructor
  · rw [mem_commutant_iff_compress hc hj, mem_commutant_iff_compress hc hj,
      mem_commutant_iff_compress hc hj]
    exact fun h ↦ ⟨⟨fun f hf g hg ↦ h f (.inl hf) g (.inl hg),
      fun f hf g hg ↦ h f (.inr hf) g (.inr hg)⟩, hw ▸ h f₀ (.inl hf₀) g₀ (.inr hg₀)⟩
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    refine mem_evenAlgebra_union_commutant hc hr hf₀ hg₀ hf hg h₁ h₂ fun y ↦ ?_
    have := congrArg j (DFunLike.congr_fun h y)
    rw [hw] at this
    exact (apply_compress (A := c f₀ * c g₀) (hr f₀ g₀) (x y)).symm.trans this

omit [CompleteSpace F] in
private theorem mem_iff_of_coe_eq_centralizer {A B M : VonNeumannAlgebra H}
    (hM : (M : Set (H →L[ℂ] H)) = Set.centralizer (A ∪ B : Set (H →L[ℂ] H))) {x : H →L[ℂ] H} :
    x ∈ M ↔ x ∈ A.commutant ∧ x ∈ B.commutant := by
  rw [← SetLike.mem_coe, hM, Set.centralizer_union, VonNeumannAlgebra.mem_commutant_iff,
    VonNeumannAlgebra.mem_commutant_iff]
  rfl

/-- The average over the product of two orthogonal fields, one from each of two real orthogonal
sets, is a normal conditional expectation of the common commutant of their even algebras onto the
commutant of the even algebra of the union. It dominates one half of the identity.
`module: even-expectations.gap` -/
theorem exists_isNormalExpectation_gap (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hVW : ∀ f ∈ V, ∀ g ∈ W, (inner ℂ f g).re = 0) (hf₀ : f₀ ∈ V) (hg₀ : g₀ ∈ W)
    (hf : ‖f₀‖ = 1) (hg : ‖g₀‖ = 1) {M : VonNeumannAlgebra H}
    (hM : (M : Set (H →L[ℂ] H)) = Set.centralizer
      (evenAlgebra c j V ∪ evenAlgebra c j W : Set (H →L[ℂ] H))) :
    ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsNormalExpectation (evenAlgebra c j (V ∪ W)).commutant M E ∧
        ∀ x ∈ M, 0 ≤ x → (2⁻¹ : ℝ) • x ≤ E x := by
  obtain ⟨w, hw⟩ : ∃ w, w = compress j (c f₀ * c g₀) := ⟨_, rfl⟩
  obtain ⟨hws, hw₂, hconj⟩ := hc.mul_mul_mem_evenAlgebra_commutant hj hVW hf₀ hg₀ hf hg hw
  have hiff {x : H →L[ℂ] H} := mem_union_commutant_iff hc hj hf₀ hg₀ hf hg hw (x := x)
  have hMiff {x : H →L[ℂ] H} := mem_iff_of_coe_eq_centralizer hM (x := x)
  have hw₂' (a) : w * (w * a) = -a := by rw [← mul_assoc, hw₂, neg_one_mul]
  refine ⟨_, isNormalExpectation_average (w := w) (fun x hx ↦ hMiff.mpr (hiff.mp hx).1)
    (by rw [hws, mul_neg, hw₂, neg_neg]) (fun x hx ↦ (hiff.mp hx).2) fun x hx ↦ ?_⟩
  refine (evenAlgebra c j (V ∪ W)).commutant.smul_mem (hiff.mpr ⟨hMiff.mp (add_mem hx ?_), ?_⟩) _
  · rw [hws, mul_neg]
    exact neg_mem (hMiff.mpr ⟨hconj V (.inl rfl) x (hMiff.mp hx).1,
      hconj W (.inr rfl) x (hMiff.mp hx).2⟩)
  · rw [hws]
    simp only [mul_add, add_mul, mul_assoc, hw₂, hw₂', mul_neg, neg_mul, mul_one, neg_neg]
    abel

/-! ### The parity of one summand -/

/-- The parity of the second summand of `h ⊕ h`, transported to `F` by an implementer of `R`. It
anticommutes with the fields that `R` puts into the second summand, commutes with those of the first
one, and preserves the even part. A step in the proof of `module: even-expectations.sum`. -/
theorem IsFockRep.exists_summandParity (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h)) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) :
    ∃ v₀ : F →L[ℂ] F, star v₀ = v₀ ∧ v₀ * v₀ = 1 ∧
      (∀ f, (R f).fst = 0 → v₀ * c f = -(c f * v₀)) ∧
      (∀ f, (R f).snd = 0 → v₀ * c f = c f * v₀) ∧
      ∀ x, v₀ (j x) ∈ Set.range j := by
  obtain ⟨P, hPs, hP₂, hP, hPc⟩ := hc.exists_parity
  obtain ⟨c', hc', hcc'⟩ := hc.exists_tensor hc hPs hP₂ hP hPc
  obtain ⟨U, hU⟩ := hc.exists_implementer hc' R e hR
  let κ := U.symm.conjStarAlgEquiv
  have hκ (f : h) : κ (c' (R f)) = c f := ContinuousLinearMap.ext fun x ↦ by
    change U.symm (c' (R f) (U x)) = c f x
    rw [← hU, LinearIsometryEquiv.symm_apply_apply]
  have hm := HilbertTensor.map_mul_map (E := F) (F := F)
  have hneg₁ (a b : F →L[ℂ] F) : HilbertTensor.map (-a) b = -HilbertTensor.map a b :=
    HilbertTensor.ext_tmul fun x y ↦ by simp
  have hneg₂ (a b : F →L[ℂ] F) : HilbertTensor.map a (-b) = -HilbertTensor.map a b :=
    HilbertTensor.ext_tmul fun x y ↦ by simp
  have h0₁ (b : F →L[ℂ] F) : HilbertTensor.map (0 : F →L[ℂ] F) b = 0 :=
    HilbertTensor.map_eq_zero_iff.mpr (.inl rfl)
  have h0₂ (a : F →L[ℂ] F) : HilbertTensor.map a (0 : F →L[ℂ] F) = 0 :=
    HilbertTensor.map_eq_zero_iff.mpr (.inr rfl)
  set v₀ := κ (HilbertTensor.map 1 P) with hv₀
  -- the implemented total parity is a multiple of `P`
  set Q := κ (HilbertTensor.map P P) with hQ
  have hQ₂ : Q * Q = 1 := by rw [hQ, ← map_mul, hm, hP₂, HilbertTensor.map_one, map_one]
  have hQc (f : h) : Q * c f = -(c f * Q) := by
    obtain ⟨f₁, f₂, hf⟩ : ∃ f₁ f₂, R f = WithLp.toLp 2 (f₁, f₂) := ⟨_, _, rfl⟩
    rw [← hκ f, hf, hcc', hQ, ← map_mul, ← map_mul, ← map_neg]
    refine congrArg κ ?_
    rw [mul_add, add_mul, hm, hm, hm, hm, hPc, hPc, hneg₁, hneg₂, mul_one, one_mul, neg_add]
  obtain ⟨z, hz⟩ := hc.eq_smul_one (T := Q * P) fun f ↦ by
    change Q * P * c f = c f * (Q * P)
    rw [mul_assoc, hPc, mul_neg, ← mul_assoc, hQc, neg_mul, neg_neg, mul_assoc]
  have hQP : Q = z • P := by
    rw [← mul_one Q, ← hP₂, ← mul_assoc, hz, smul_mul_assoc, one_mul]
  have hz₀ : z ≠ 0 := by
    rintro rfl
    have := DFunLike.congr_fun hQ₂ Ω
    rw [hQP] at this
    have hΩ : Ω = 0 := by simpa using this.symm
    simpa [hΩ] using hc.norm_vacuum
  have hvP : v₀ * P = P * v₀ := by
    have : v₀ * Q = Q * v₀ := by
      rw [hQ, hv₀, ← map_mul, ← map_mul, hm, hm, one_mul, mul_one]
    rw [hQP, mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ hz₀ this
  refine ⟨v₀, ?_, ?_, fun f hf ↦ ?_, fun f hf ↦ ?_, fun x ↦ ?_⟩
  · rw [hv₀, ← map_star, HilbertTensor.star_map, star_one, hPs.star_eq]
  · rw [hv₀, ← map_mul, hm, hP₂, one_mul, HilbertTensor.map_one, map_one]
  · replace hf : R f = WithLp.toLp 2 (0, (R f).snd) := by rw [← hf]; rfl
    rw [← hκ f, hf, hcc', map_zero, h0₁, zero_add, hv₀, ← map_mul, ← map_mul, ← map_neg, hm, hm,
      hPc, hneg₂, one_mul, mul_one]
  · replace hf : R f = WithLp.toLp 2 ((R f).fst, 0) := by rw [← hf]; rfl
    rw [← hκ f, hf, hcc', map_zero, h0₂, add_zero, hv₀, ← map_mul, ← map_mul, hm, hm]
    simp only [one_mul, mul_one]
  · refine (hc.mem_range_iff hj hP hPc _).1.mpr ?_
    have hx : P (j x) = j x := (hc.mem_range_iff hj hP hPc _).1.mp ⟨x, rfl⟩
    have := DFunLike.congr_fun hvP (j x)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hx] at this
    exact this.symm

/-- If a real-linear isometry of `h` onto `h ⊕ h` with square summable defect puts `V` into the
second and `W` into the first summand, then the average over the parity of one summand is a normal
conditional expectation of the even algebra of `V ∪ W` onto the von Neumann algebra that the even
algebras of `V` and `W` generate. It dominates one half of the identity.
`module: even-expectations.sum` -/
theorem exists_isNormalExpectation_sum (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h)) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2)
    (hV : ∀ f ∈ V, R f = WithLp.toLp 2 (0, f)) (hW : ∀ f ∈ W, R f = WithLp.toLp 2 (f, 0))
    (hf₀ : f₀ ∈ V) (hg₀ : g₀ ∈ W) (hf : ‖f₀‖ = 1) (hg : ‖g₀‖ = 1)
    {N : VonNeumannAlgebra H} (hN : (N : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
      (evenAlgebra c j V ∪ evenAlgebra c j W : Set (H →L[ℂ] H)))) :
    ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalExpectation N (evenAlgebra c j (V ∪ W)) E ∧
      ∀ x ∈ evenAlgebra c j (V ∪ W), 0 ≤ x → (2⁻¹ : ℝ) • x ≤ E x := by
  have hVW : ∀ f ∈ V, ∀ g ∈ W, (inner ℂ f g).re = 0 := fun f hf g hg ↦ by
    have h₁ : f + g = R.symm (WithLp.toLp 2 (g, f)) := by
      rw [LinearIsometryEquiv.eq_symm_apply, map_add, hV f hf, hW g hg, ← WithLp.toLp_add]
      simp
    have h₂ := congrArg (‖·‖ ^ 2) h₁
    simp only [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2,
      norm_add_sq (𝕜 := ℂ), WithLp.toLp_fst, WithLp.toLp_snd] at h₂
    have h₃ : RCLike.re (inner ℂ f g) = 0 := by linarith
    exact h₃
  have hr (f g : h) (x : H) : (c f * c g) (j x) ∈ Set.range j := hj.apply_mem_range hc f g x
  obtain ⟨w, hw⟩ : ∃ w, w = compress j (c f₀ * c g₀) := ⟨_, rfl⟩
  obtain ⟨hws, hw₂, hconj⟩ := hc.mul_mul_mem_evenAlgebra_commutant hj hVW hf₀ hg₀ hf hg hw
  have hiff {x : H →L[ℂ] H} := mem_union_commutant_iff hc hj hf₀ hg₀ hf hg hw (x := x)
  have hM : (N.commutant : Set (H →L[ℂ] H)) = Set.centralizer
      (evenAlgebra c j V ∪ evenAlgebra c j W : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_commutant, hN, Set.centralizer_centralizer_centralizer]
  have hMiff {x : H →L[ℂ] H} := mem_iff_of_coe_eq_centralizer hM (x := x)
  obtain ⟨v₀, hv₀s, hv₀₂, h₀V, h₀W, hv₀j⟩ := hc.exists_summandParity hj R e hR
  have hv₀V (f) (hf : f ∈ V) : v₀ * c f = -(c f * v₀) :=
    h₀V f (congrArg WithLp.fst (hV f hf))
  have hv₀W (f) (hf : f ∈ W) : v₀ * c f = c f * v₀ :=
    h₀W f (congrArg WithLp.snd (hW f hf))
  obtain ⟨v, hv⟩ : ∃ v, v = compress j v₀ := ⟨_, rfl⟩
  have hvs : star v = v := by rw [hv, star_compress, hv₀s]
  have hv₂ : v * v = 1 := by rw [hv, ← compress_mul _ hv₀j, hv₀₂, compress_one]
  have hvM : v ∈ N.commutant := by
    have key {f g : h} (h : v₀ * (c f * c g) = c f * c g * v₀) :
        compress j (c f * c g) * v = v * compress j (c f * c g) := by
      rw [hv, ← compress_mul _ hv₀j, ← compress_mul v₀ (hr f g), h]
    refine hMiff.mpr ⟨(mem_commutant_iff_compress hc hj).mpr fun f hf g hg ↦ key ?_,
      (mem_commutant_iff_compress hc hj).mpr fun f hf g hg ↦ key ?_⟩
    · rw [← mul_assoc, hv₀V f hf, neg_mul, mul_assoc, hv₀V g hg, mul_neg, neg_neg,
        mul_assoc]
    · rw [← mul_assoc, hv₀W f hf, mul_assoc, hv₀W g hg, mul_assoc]
  have hvw : v * w = -(w * v) := by
    rw [hv, hw, ← compress_mul v₀ (hr f₀ g₀), ← compress_mul _ hv₀j, ← compress_neg, ← mul_assoc,
      hv₀V f₀ hf₀, neg_mul, mul_assoc, hv₀W g₀ hg₀, mul_assoc]
  have hle : (evenAlgebra c j (V ∪ W)).commutant ≤ N.commutant := fun x hx ↦
    hMiff.mpr (hiff.mp hx).1
  refine ⟨_, isNormalExpectation_average (w := v) (fun x hx ↦ ?_) (by rw [hvs, hv₂])
    (fun b hb ↦ (VonNeumannAlgebra.mem_commutant_iff.mp hvM b hb).symm) fun x hx ↦ ?_⟩
  · rw [← (evenAlgebra c j (V ∪ W)).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    exact fun m hm ↦ (VonNeumannAlgebra.mem_commutant_iff.mp (hle hm) x hx).symm
  · rw [hvs, ← N.commutant_commutant]
    refine average_mem_commutant hle hw₂ (fun x hx ↦ ?_) (fun x hx ↦ (hiff.mp hx).2)
      (fun x hx h ↦ hiff.mpr ⟨hMiff.mp hx, h⟩) hvM hv₂ hvw
      (by rwa [VonNeumannAlgebra.commutant_commutant])
    exact hMiff.mpr ⟨hconj V (.inl rfl) x (hMiff.mp hx).1, hconj W (.inr rfl) x (hMiff.mp hx).2⟩

private theorem exists_unit_mem {V : ClosedSubmodule ℝ h} (hV : V ≠ ⊥) :
    ∃ f ∈ (V : Set h), ‖f‖ = 1 := by
  obtain ⟨f, hf, hf₀⟩ : ∃ f ∈ V, f ≠ 0 := by
    by_contra! H
    exact hV (eq_bot_iff.mpr fun f hf ↦ H f hf)
  exact ⟨(‖f‖⁻¹ : ℝ) • f, V.toSubmodule.smul_mem _ hf, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf₀)]⟩

private theorem evenAlgebra_sup (hc : IsFockRep c Ω) (V W : ClosedSubmodule ℝ h) :
    evenAlgebra c j (V ⊔ W : ClosedSubmodule ℝ h) = evenAlgebra c j (V ∪ W : Set h) := by
  refine le_antisymm (evenAlgebra_mono hc j fun x hx ↦ ?_) (evenAlgebra_mono hc j ?_)
  · have : x ∈ closure ((V.toSubmodule ⊔ W.toSubmodule : Submodule ℝ h) : Set h) := hx
    refine closure_mono ?_ this
    rw [Submodule.span_union]
    exact sup_le_sup (Submodule.span_eq V.toSubmodule).ge (Submodule.span_eq W.toSubmodule).ge
  · refine (Set.union_subset ?_ ?_).trans (Submodule.subset_span.trans subset_closure)
    · exact (le_sup_left : V ≤ V ⊔ W)
    · exact (le_sup_right : W ≤ V ⊔ W)

/-- **A finite index bound for four subspaces.** Let `S = V₃ + V₄` be standard with real orthogonal
complement `V₁ + V₂`, let `V₃` and `V₄` be real orthogonal, and let `R` put `V₁` and `V₂` into
different summands of `h ⊕ h`. Then the von Neumann algebra that the even algebras of `V₁` and `V₂`
generate has finite index in the common commutant of the even algebras of `V₃` and `V₄`, with the
constant `1/4`. `module: even-expectations.finite_index` -/
theorem exists_isNormalExpectation_evenAlgebra [CompleteSpace h] (hc : IsFockRep c Ω)
    (hj : IsEvenPart c Ω j)
    (V₁ V₂ V₃ V₄ : ClosedSubmodule ℝ h) (S : StandardSubspace h)
    (hS : S.toClosedSubmodule = V₃ ⊔ V₄)
    (hS' : (S.toClosedSubmoduleᗮ : ClosedSubmodule ℝ h) = V₁ ⊔ V₂)
    (h₃₄ : ∀ f ∈ V₃, ∀ g ∈ V₄, (inner ℂ f g).re = 0)
    (h₁ : V₁ ≠ ⊥) (h₂ : V₂ ≠ ⊥) (h₃ : V₃ ≠ ⊥) (h₄ : V₄ ≠ ⊥)
    (R : h ≃ₗᵢ[ℝ] WithLp 2 (h × h)) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2)
    (hR₁ : ∀ f ∈ V₁, R f = WithLp.toLp 2 (0, f)) (hR₂ : ∀ f ∈ V₂, R f = WithLp.toLp 2 (f, 0))
    {N M : VonNeumannAlgebra H} (hN : (N : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
      (evenAlgebra c j V₁ ∪ evenAlgebra c j V₂ : Set (H →L[ℂ] H))))
    (hM : (M : Set (H →L[ℂ] H)) = Set.centralizer
      (evenAlgebra c j V₃ ∪ evenAlgebra c j V₄ : Set (H →L[ℂ] H))) :
    ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalExpectation N M E ∧
      ∀ x ∈ M, 0 ≤ x → (4⁻¹ : ℝ) • x ≤ E x := by
  obtain ⟨f₁, hf₁, hn₁⟩ := exists_unit_mem h₁
  obtain ⟨f₂, hf₂, hn₂⟩ := exists_unit_mem h₂
  obtain ⟨f₃, hf₃, hn₃⟩ := exists_unit_mem h₃
  obtain ⟨f₄, hf₄, hn₄⟩ := exists_unit_mem h₄
  have hdual : (evenAlgebra c j (V₃ ∪ V₄ : Set h)).commutant =
      evenAlgebra c j (V₁ ∪ V₂ : Set h) := by
    rw [← evenAlgebra_sup hc, ← evenAlgebra_sup hc, ← hS, ← hS', evenAlgebra_commutant hc hj]
  obtain ⟨E₁, hE₁, hb₁⟩ := exists_isNormalExpectation_gap hc hj h₃₄ hf₃ hf₄ hn₃ hn₄ hM
  obtain ⟨E₂, hE₂, hb₂⟩ := exists_isNormalExpectation_sum hc hj R e hR hR₁ hR₂ hf₁ hf₂ hn₁ hn₂ hN
  rw [hdual] at hE₁
  have h := hE₁.comp hE₂ (by norm_num) hb₁ hb₂
  refine ⟨_, h.1, fun x hx hx₀ ↦ ?_⟩
  have := h.2 x hx hx₀
  rwa [show (2⁻¹ * 2⁻¹ : ℝ) = 4⁻¹ by norm_num] at this

end fields

end CftAnyons
