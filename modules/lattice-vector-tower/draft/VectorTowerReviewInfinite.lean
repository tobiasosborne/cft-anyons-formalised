import CftAnyons.Results.Nets.FiniteSpinTowerExists
import CftAnyons.Results.Limits.TraceInBases
import CftAnyons.ForMathlib.LpDiagonal
import CftAnyons.ForMathlib.HilbertBasisEmbedding
import CftAnyons.ForMathlib.ScalarOfCommute
import CftAnyons.ForMathlib.CfcEigenvector
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! Review of the tranche `lattice-vector-tower`: a finite spin tower over a net on the infinite-dimensional
space `ℓ²(ℕ)`, with heat `diag (2^{-a})`, so that the hypotheses of `exists_latticeVectorTower` hold together
in infinite dimension. The local algebras are the scalars and the rotations are trivial. -/

open ContinuousLinearMap Filter Set Topology CftAnyons
open scoped InnerProductSpace ENNReal ComplexOrder

noncomputable section
namespace CftAnyons.VTInfinite

abbrev Seq := lp (fun _ : ℕ ↦ ℂ) 2
def e : HilbertBasis ℕ ℂ Seq := .ofRepr (.refl ℂ _)

theorem basis_ext {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (b : HilbertBasis ι ℂ E) {U V : E →L[ℂ] F} (h : ∀ i, U (b i) = V (b i)) : U = V := by
  ext x
  have hU := (b.hasSum_repr x).mapL U
  have hV := (b.hasSum_repr x).mapL V
  simp only [map_smul] at hU hV
  simp only [h] at hU
  exact hU.unique hV

/-! ### Net -/

def scal : VonNeumannAlgebra Seq :=
  VonNeumannAlgebra.commutant
    { toStarSubalgebra := ⊤
      centralizer_centralizer' := Set.eq_univ_of_forall fun _ _ h ↦ (h _ (Set.mem_univ _)).symm }

theorem commute_scal {a : Seq →L[ℂ] Seq} (ha : a ∈ scal) (b : Seq →L[ℂ] Seq) : Commute b a :=
  VonNeumannAlgebra.mem_commutant_iff.mp ha b (Set.mem_univ b)

def net : CircleNet Seq where
  algebras := ⟨fun _ ↦ scal, fun _ _ _ ↦ le_rfl⟩
  locality _ _ _ _ hb := commute_scal hb _
  vacuum := e 0
  vacuum_norm := e.orthonormal.1 0

/-! ### Heat -/

def dg (x : ℕ → ℝ) (h : ∀ i, |x i| ≤ 1) : Seq →L[ℂ] Seq :=
  lp.diagonal (fun i ↦ ((x i : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) zero_le_one fun i ↦ by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ (h i) (norm_nonneg _) ContinuousLinearMap.norm_id_le

theorem dg_apply (x : ℕ → ℝ) (h) (ξ : Seq) (i : ℕ) : dg x h ξ i = (x i : ℂ) * ξ i := rfl

theorem e_apply (a i : ℕ) : (e a : Seq) i = if i = a then 1 else 0 := by
  classical
  have h : (e a : Seq) = lp.single 2 a (1 : ℂ) := (e.repr_symm_single a).symm.trans rfl
  rw [h, lp.single_apply]
  by_cases hi : i = a
  · subst hi; simp
  · simp [hi]

theorem dg_e (x : ℕ → ℝ) (h) (a : ℕ) : dg x h (e a) = (x a : ℂ) • e a := by
  apply lp.ext
  funext i
  rw [dg_apply, lp.coeFn_smul, Pi.smul_apply, e_apply]
  by_cases hi : i = a <;> simp [hi]

theorem dg_sa (x : ℕ → ℝ) (h) : IsSelfAdjoint (dg x h) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', dg, lp.adjoint_diagonal]
  apply basis_ext e
  intro a
  apply lp.ext
  funext i
  rw [lp.diagonal_apply, lp.diagonal_apply]
  congr 1
  rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_one]
  congr 1

theorem dg_nonneg (x : ℕ → ℝ) (h) (h0 : ∀ i, 0 ≤ x i) : 0 ≤ dg x h := by
  have hs (i) : |√(x i)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 ((le_abs_self _).trans (h i))
  have : dg x h = star (dg (fun i ↦ √(x i)) hs) * dg (fun i ↦ √(x i)) hs := by
    rw [(dg_sa _ hs).star_eq]
    ext ξ i
    change (x i : ℂ) * ξ i = (√(x i) : ℂ) * ((√(x i) : ℂ) * ξ i)
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (h0 i)]
  rw [this]
  exact star_mul_self_nonneg _

def w (a : ℕ) : ℝ := (1 / 2) ^ a
theorem w_pos (a) : 0 < w a := by unfold w; positivity
theorem w_le (a) : w a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem w_abs (a) : |w a| ≤ 1 := by rw [abs_of_pos (w_pos a)]; exact w_le a

def heat : Seq →L[ℂ] Seq := dg w w_abs

theorem heat_nonneg : 0 ≤ heat := dg_nonneg _ _ fun a ↦ (w_pos a).le

section General
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
  {X : H →L[ℂ] H} (h0 : 0 ≤ X) (hX : ∀ a, X (e a) = (w a : ℂ) • e a)
include h0 hX
theorem gen_rpow {t : ℝ} (ht : 0 < t) (a : ℕ) : (X ^ t) (e a) = ((w a ^ t : ℝ) : ℂ) • e a := by
  have hn : IsStarNormal X := h0.isSelfAdjoint.isStarNormal
  rw [CFC.rpow_eq_cfc_real h0, cfc_real_eq_complex _ h0.isSelfAdjoint]
  have hc : Continuous fun z : ℂ ↦ ((z.re ^ t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((Real.continuous_rpow_const ht.le).comp Complex.continuous_re)
  rw [cfc_apply_of_apply_eq_smul_of_continuous hc X (hX a), Complex.ofReal_re]

theorem gen_trace {t : ℝ} (ht : 0 < t) : extendedTraceNorm (X ^ t) ≠ ⊤ := by
  rw [extendedTraceNorm_eq_tsum _ CFC.rpow_nonneg e]
  have h (a : ℕ) : ‖⟪e a, (X ^ t) (e a)⟫_ℂ‖ₑ = ENNReal.ofReal ((1 / 2) ^ t) ^ a := by
    rw [gen_rpow e h0 hX ht, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 a]
    simp only [map_one, one_pow, mul_one]
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (w_pos a).le t),
      ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [w, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      mul_comm]
  simp only [h]
  rw [ENNReal.tsum_geometric]
  refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.rpow_lt_one (by norm_num) (by norm_num) ht)
end General

theorem heat_dynamics : NetDynamics net.vacuum (fun _ ↦ 1) heat where
  norm_vacuum := net.vacuum_norm
  nonneg := heat_nonneg
  le_one := by
    have h1 (i) : |1 - w i| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 (w_le i))]; linarith [w_pos i]
    rw [← sub_nonneg]
    have : 1 - heat = dg (fun i ↦ 1 - w i) h1 := by
      ext ξ i
      change ξ i - (w i : ℂ) * ξ i = ((1 - w i : ℝ) : ℂ) * ξ i
      push_cast; ring
    rw [this]
    exact dg_nonneg _ _ fun i ↦ sub_nonneg.2 (w_le i)
  injective := by
    rw [injective_iff_map_eq_zero]
    intro ξ h
    apply lp.ext
    funext i
    have := congrArg (fun η : Seq ↦ η i) h
    change (w i : ℂ) * ξ i = 0 at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.ofReal_ne_zero.2 (w_pos i).ne')
  apply_vacuum := by
    refine (dg_e w w_abs 0).trans ?_
    simp [w, net]
  eq_smul_vacuum_of_apply_eq ξ h := by
    refine ⟨ξ 0, ?_⟩
    apply lp.ext
    funext i
    change ξ i = ξ 0 * (e 0 : Seq) i
    rw [e_apply]
    by_cases hi : i = 0
    · simp [hi]
    · have := congrArg (fun η : Seq ↦ η i) h
      change (w i : ℂ) * ξ i = ξ i at this
      have hw : (w i : ℂ) - 1 ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (pow_lt_one₀ (by norm_num) (by norm_num) hi : w i < 1).ne
      have h0 : ((w i : ℂ) - 1) * ξ i = 0 := by rw [sub_mul, this, one_mul, sub_self]
      simp [hi, (mul_eq_zero.1 h0).resolve_left hw]
  extendedTraceNorm_rpow_ne_top _ ht := gen_trace e heat_nonneg (dg_e w w_abs) ht
  rotation_comp _ := rfl

/-! ### Code: `e a ↦ |a a … a⟩` -/

section Words
variable (n : ℕ) [NeZero n]
abbrev WSp := lp (fun _ : ZMod n → ℕ ↦ ℂ) 2
def wd : HilbertBasis (ZMod n → ℕ) ℂ (WSp n) := .ofRepr (.refl ℂ _)

theorem ex_code : ∃ J : Seq →ₗᵢ[ℂ] WSp n, ∀ a, J (e a) = wd n fun _ ↦ a := by
  obtain ⟨J, h, -⟩ := e.exists_isometry_of_embedding (wd n)
    ⟨fun a _ ↦ a, fun a b h ↦ congrFun h 0⟩
  exact ⟨J, h⟩
def code : Seq →ₗᵢ[ℂ] WSp n := (ex_code n).choose
theorem code_e (a) : code n (e a) = wd n fun _ ↦ a := (ex_code n).choose_spec a

theorem ex_shift : ∃ J : WSp n →L[ℂ] WSp n, IsBinShift (wd n) J := by
  obtain ⟨J, h⟩ := (wd n).exists_isometryEquiv_of_equiv (wd n)
    ((Equiv.addRight (1 : ZMod n)).arrowCongr (Equiv.refl ℕ))
  refine ⟨J.toContinuousLinearEquiv, fun w ↦ (h w).trans ?_⟩
  congr 1
  funext i
  change w (i + -1) = w (i - 1)
  rw [sub_eq_add_neg]
def shift : WSp n →L[ℂ] WSp n := (ex_shift n).choose
theorem shift_spec : IsBinShift (wd n) (shift n) := (ex_shift n).choose_spec

def dup {n m : ℕ} (v : ZMod n → ℕ) (j : ZMod m) : ℕ := v ((j.val / 2 : ℕ) : ZMod n)

theorem dup_child {n m : ℕ} [NeZero n] [NeZero m] (hm : m = 2 * n) (v : ZMod n → ℕ) (p : ZMod n) :
    dup v (2 * (p.val : ZMod m)) = v p ∧ dup v (2 * (p.val : ZMod m) + 1) = v p := by
  subst hm
  have key (c : Fin 2) : dup v (2 * (p.val : ZMod (2 * n)) + (c.val : ZMod (2 * n))) = v p := by
    let j := 2 * (p.val : ZMod (2 * n)) + (c.val : ZMod (2 * n))
    have h := binChildren_inverse n j
    have h2 := (binChildren_bijective n).1 (a₁ := (((j.val / 2 : ℕ) : ZMod n), ⟨j.val % 2, by omega⟩))
      (a₂ := (p, c)) h
    exact congrArg v (congrArg Prod.fst h2)
  exact ⟨by simpa using key 0, by simpa using key 1⟩

theorem eq_dup_iff {n m : ℕ} [NeZero n] [NeZero m] (hm : m = 2 * n) (v : ZMod n → ℕ) (v' : ZMod m → ℕ) :
    v' = dup v ↔ ∀ p : ZMod n, (v' (2 * (p.val : ZMod m)), v' (2 * (p.val : ZMod m) + 1)) = (v p, v p) := by
  constructor
  · rintro rfl p
    rw [(dup_child hm v p).1, (dup_child hm v p).2]
  · intro h
    funext j
    subst hm
    have hj := binChildren_inverse n j
    have hp := h ((j.val / 2 : ℕ) : ZMod n)
    obtain h0 | h0 : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
    · rw [h0, Nat.cast_zero, add_zero] at hj
      have := congrArg Prod.fst hp
      rwa [hj] at this
    · rw [h0, Nat.cast_one] at hj
      have := congrArg Prod.snd hp
      rwa [hj] at this

theorem ex_pair {n m : ℕ} [NeZero n] [NeZero m] (hm : m = 2 * n) :
    ∃ J : WSp n →ₗᵢ[ℂ] WSp m, ∀ v, J (wd n v) = wd m (dup v) := by
  obtain ⟨J, h, -⟩ := (wd n).exists_isometry_of_embedding (wd m)
    ⟨dup, fun a b h ↦ funext fun p ↦ by
      rw [← (dup_child hm a p).1, ← (dup_child hm b p).1, h]⟩
  exact ⟨J, h⟩

open Classical in
def circ (n m : ℕ) [NeZero n] [NeZero m] (hm : m = 2 * n) : BinCircuit n m hm (wd n) (wd m) 0 0 where
  pair _ a x := if x = (a, a) then 1 else 0
  hasSum_pair _ a a' := by
    convert hasSum_single (a, a) (f := fun x : ℕ × ℕ ↦ starRingEnd ℂ (if x = (a, a) then 1 else 0) *
      (if x = (a', a') then (1 : ℂ) else 0)) (fun x hx ↦ by simp [hx]) using 1
    simp
  pairOp := (ex_pair hm).choose.toContinuousLinearMap
  inner_pairOp v v' := by
    change ⟪wd m v', (ex_pair hm).choose (wd n v)⟫_ℂ = _
    rw [(ex_pair hm).choose_spec, orthonormal_iff_ite.1 (wd m).orthonormal, Finset.prod_ite_zero]
    simp only [Finset.mem_univ, true_implies, Finset.prod_const_one]
    exact if_congr (eq_dup_iff hm v v') rfl rfl
  layers := []
  length_layers_le := by simp
  pairwise_disjoint := by simp

theorem circ_code {n m : ℕ} [NeZero n] [NeZero m] (hm : m = 2 * n) :
    (circ n m hm).op ∘L (code n).toContinuousLinearMap = (code m).toContinuousLinearMap := by
  apply basis_ext e
  intro a
  change (ex_pair hm).choose (code n (e a)) = code m (e a)
  rw [code_e, code_e, (ex_pair hm).choose_spec]
  rfl
end Words

instance (k : ℕ) : NeZero (2 ^ k) := ⟨pow_ne_zero _ two_ne_zero⟩

def cst (a : Seq →L[ℂ] Seq) : ℂ := ⟪e 0, a (e 0)⟫_ℂ
theorem cst_le (a) : ‖cst a‖ ≤ ‖a‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  have := a.le_opNorm (e 0)
  rw [e.orthonormal.1 0] at this ⊢
  linarith

def cvc : CyclicVectorCode net (fun _ ↦ 1) where
  n k := 2 ^ k
  n_succ k := pow_succ' 2 k
  β _ := ℕ
  countable _ := inferInstance
  𝒟 k := WSp (2 ^ k)
  basis k := wd (2 ^ k)
  shift k := shift (2 ^ k)
  isBinShift k := shift_spec (2 ^ k)
  code k := (code (2 ^ k)).toContinuousLinearMap
  adjoint_comp_code k := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (code (2 ^ k)).norm_map
  shift_comp_code k := by
    apply basis_ext e
    intro a
    change shift (2 ^ k) (code (2 ^ k) (e a)) = code (2 ^ k) (e a)
    rw [code_e, shift_spec]
  depth := 0
  width := 0
  circuit k := circ (2 ^ k) (2 ^ (k + 1)) (pow_succ' 2 k)
  summable := by simp only [circ_code, sub_self, norm_zero, summable_zero]
  lift _ _ _ a k := cst a • 1
  eventually_isBinSupportedOn _ J _ a := by
    filter_upwards [exists_cellArc_compactlyInside J
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))] with k hk
    obtain ⟨j, r, hr, hrn, hJ⟩ := hk
    exact ⟨j, r, hr, hrn, hJ, IsBinSupportedOn.scalar _⟩
  norm_lift_le _ _ _ a k := (norm_smul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (cst_le _))
  adjoint_lift _ _ _ a k := by
    rw [← star_eq_adjoint, star_smul, star_one]
    congr 1
    change star ⟪e 0, (a : Seq →L[ℂ] Seq) (e 0)⟫_ℂ = ⟪e 0, (star (a : Seq →L[ℂ] Seq)) (e 0)⟫_ℂ
    rw [star_eq_adjoint, adjoint_inner_right]
    exact inner_conj_symm _ _
  tendsto_lift _ _ _ a := by
    have h (k : ℕ) : (cst a • (1 : WSp (2 ^ k) →L[ℂ] WSp (2 ^ k))) ∘L (code (2 ^ k)).toContinuousLinearMap -
        (code (2 ^ k)).toContinuousLinearMap ∘L (a : Seq →L[ℂ] Seq) = 0 := by
      have ha : (a : Seq →L[ℂ] Seq) = cst a • 1 :=
        eq_inner_smul_one_of_forall_commute (commute_scal a.2) (e.orthonormal.1 0)
      ext1 x
      have hx := DFunLike.congr_fun ha x
      change cst a • code (2 ^ k) x - code (2 ^ k) ((a : Seq →L[ℂ] Seq) x) = 0
      rw [hx]
      change cst a • code (2 ^ k) x - code (2 ^ k) (cst a • x) = 0
      rw [map_smul, sub_self]
    simp only [h, norm_zero, tendsto_const_nhds]

/-- A finite spin tower over a net on an infinite-dimensional space. -/
theorem exists_infinite : ¬ FiniteDimensional ℂ Seq ∧ NetDynamics net.vacuum (fun _ ↦ 1) heat ∧
    Nonempty (FiniteSpinTower net (fun _ ↦ 1) heat) := by
  refine ⟨fun h ↦ ?_, heat_dynamics, nonempty_finiteSpinTower net _ heat heat_dynamics cvc⟩
  exact not_finite_iff_infinite.2 (inferInstanceAs (Infinite ℕ)) e.orthonormal.linearIndependent.finite

end CftAnyons.VTInfinite
#print axioms CftAnyons.VTInfinite.exists_infinite
