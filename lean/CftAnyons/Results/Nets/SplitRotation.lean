/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.MajoranaSpace
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import CftAnyons.Defs.ShortArc
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.NearbyOrthogonalUnit
import CftAnyons.ForMathlib.PeriodicPlateau
import CftAnyons.ForMathlib.RotationIsometry
import CftAnyons.ForMathlib.StandardSubspaceNonzero
import CftAnyons.Results.Nets.HilbertSchmidtAbsorption
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SplitRotation.Multipliers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A real rotation that separates the one-particle spaces of two arcs

Let `J` be an arc compactly inside the arc `I`. There is a real-linear isometry `R` of the
one-particle space `ℓ²(ℕ)` of the real fermion onto `ℓ²(ℕ) ⊕ ℓ²(ℕ)` that is `x ↦ (x, 0)` on the
vectors localised in the complement of `I`, is `x ↦ (0, x)` on the vectors localised in `J`, and has
a Hilbert–Schmidt antilinear part.

## Main results

* `CftAnyons.exists_almost_complex_pair`: every arc carries real orthonormal pairs `g, g'` with
  `I • g` as close to `g'` as we like.
* `CftAnyons.exists_split_rotation`: the rotation `R`.

## Implementation notes

`R` is a product `Q ∘ T`. The absorption `T` moves only almost complex pairs that are localised in
disjoint arcs between `J` and the complement of `I`. The rotation `Q` has the angle `α`, a smooth
function of the turn that is `0` off `I` and `π / 2` on `J`, and acts by multiplication by `cos α`
and `sin α`.
-/

@[expose] public section

open Filter Set Topology
open scoped ClosedSubmodule ContDiff

namespace CftAnyons

/-! ### Almost complex pairs -/

/-- For every proper arc `K` there are vectors `g` and `g'` localised in `K` that are orthonormal
for the real inner product and for which `I • g` is as close to `g'` as we like.
`module: split-rotation.pairs` -/
theorem exists_almost_complex_pair (K : ProperArc) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ majoranaSpace (K : Set (OnePoint ℝ)), ∃ g' ∈ majoranaSpace (K : Set (OnePoint ℝ)),
      ‖g‖ = 1 ∧ ‖g'‖ = 1 ∧ (inner ℂ g g').re = 0 ∧ ‖Complex.I • g - g'‖ < ε := by
  obtain ⟨M, h1, hmul, hadd, hsymm, hmem, -, ⟨c, s, hcs, hlim⟩, -⟩ := exists_turnMultiplication
  obtain ⟨x, hx, hx₀⟩ : ∃ x ∈ majoranaSpace (K : Set (OnePoint ℝ)), x ≠ 0 := by
    obtain ⟨V, hV⟩ := exists_standardSubspace_majoranaSpace (S := (K : Set (OnePoint ℝ)))
      (K.isOpen.interior_eq.symm ▸ K.isConnected.nonempty) K.property.2.2
    have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨ell2Basis ℕ 0, 0, fun h ↦ by
      simpa [h] using (ell2Basis ℕ).orthonormal.1 0⟩
    rw [← hV]
    by_contra! h
    exact V.toClosedSubmodule_ne_bot
      (le_bot_iff.mp fun x hx ↦ ClosedSubmodule.mem_bot.mpr (h x hx))
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
  obtain ⟨η, hη⟩ : ∃ η, η = min (1 / 2) (ε / 4) := ⟨_, rfl⟩
  have hη₀ : 0 < η := hη ▸ by positivity
  have hη₁ : η ≤ 1 / 2 := hη ▸ min_le_left _ _
  have hη₂ : η ≤ ε / 4 := hη ▸ min_le_right _ _
  obtain ⟨N, hN⟩ := ((hlim x).eventually_le_const (u := η * ‖x‖ / 2) (by positivity)).exists
  -- The cosine part of `x` is at least half as long as `x`.
  have hsq : ‖M (c N) x‖ ^ 2 + ‖M (s N) x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq]
    rw [hsymm, hsymm, ← hmul, ← hmul, ← inner_add_right, ← hadd, hcs, h1]
  have hp : ‖x‖ / 2 ≤ ‖M (c N) x‖ := by
    have h₁ : ‖M (s N) x‖ ≤ ‖M (c N) x‖ + ‖x‖ / 4 := by
      have h := norm_sub_norm_le (M (s N) x) (Complex.I • M (c N) x)
      rw [norm_sub_rev, norm_smul, Complex.norm_I, one_mul] at h
      nlinarith
    by_contra! h
    nlinarith [norm_nonneg (M (c N) x), norm_nonneg (M (s N) x)]
  have hp₀ : 0 < ‖M (c N) x‖ := by linarith
  let V := majoranaSpace (K : Set (OnePoint ℝ))
  have hgV : ‖M (c N) x‖⁻¹ • M (c N) x ∈ V := V.smul_mem _ (hmem _ _ x hx)
  have huV : ‖M (c N) x‖⁻¹ • M (s N) x ∈ V := V.smul_mem _ (hmem _ _ x hx)
  have hg : ‖‖M (c N) x‖⁻¹ • M (c N) x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp₀.ne']
  have : CompleteSpace V.toSubmodule := V.isClosed.completeSpace_coe
  have : V.toSubmodule.HasOrthogonalProjection := .ofCompleteSpace _
  obtain ⟨g', hg'V, hg', hgg', hd⟩ :=
    V.toSubmodule.exists_norm_eq_one_inner_eq_zero_norm_sub_le hgV huV
      (y := Complex.I • ‖M (c N) x‖⁻¹ • M (c N) x) (η := η) (by rw [norm_smul, hg]; simp)
      (by
        rw [ClosedSubmodule.inner_real_eq_re_inner, inner_smul_right, inner_self_eq_norm_sq_to_K,
          hg]
        simp) (by
        rw [smul_comm, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hp₀]
        nlinarith) (by linarith)
  exact ⟨_, hgV, g', hg'V, hg, hg', hgg', by linarith⟩

/-! ### The arcs between the two arcs, and the absorption -/

/-- Vectors localised in disjoint arcs are orthogonal for the real inner product.
Auxiliary to `module: split-rotation.exists` -/
theorem re_inner_eq_zero_of_disjoint_arcs {S L : ProperArc}
    (h : Disjoint (S : Set (OnePoint ℝ)) L) {x y : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : x ∈ majoranaSpace (S : Set (OnePoint ℝ)))
    (hy : y ∈ majoranaSpace (L : Set (OnePoint ℝ))) : (inner ℂ x y).re = 0 := by
  have hLS : (L : Set (OnePoint ℝ)) ⊆ S.compl := by
    rw [ProperArc.coe_compl]
    exact interior_maximal h.subset_compl_left L.isOpen
  have hy' : y ∈ (majoranaSpace (S : Set (OnePoint ℝ)))ᗮ := by
    rw [majoranaSpace_arc_orthogonal]
    exact majoranaSpace_mono (by rw [sdiff_eq_empty.mpr hLS]; exact finite_empty) hy
  exact (ClosedSubmodule.mem_orthogonal _ _).mp hy' x hx

/-- There is a sequence of disjoint arcs over the turns from `a` to `a'`. -/
private theorem exists_arcs {a a' : ℝ} (h : a < a') (h' : a' < a + 1) :
    ∃ K : ℕ → ProperArc, Pairwise (fun k n ↦ Disjoint (K k : Set (OnePoint ℝ)) (K n)) ∧
      ∀ n, (K n : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo a a' := by
  have hd : 0 < a' - a := sub_pos.mpr h
  let u (n : ℕ) : ℝ := a + (a' - a) / (n + 1)
  have hu : StrictAnti u := fun k n hkn ↦ by
    have : (k : ℝ) < n := Nat.cast_lt.mpr hkn
    simp only [u]
    gcongr
  have hua (n : ℕ) : a < u n := lt_add_of_pos_right _ (by positivity)
  have hua' (n : ℕ) : u n ≤ a' := (hu.antitone (Nat.zero_le n)).trans_eq (by simp [u])
  have hlt (n : ℕ) : u (n + 1) < u n := hu n.lt_succ_self
  have hone (n : ℕ) : u n < u (n + 1) + 1 := by linarith [hua (n + 1), hua' n]
  let K (n : ℕ) : ProperArc := .ofTurnIoo (u (n + 1)) (u n) (hlt n) (hone n)
  have key (k n : ℕ) (hkn : k < n) : Disjoint (K n : Set (OnePoint ℝ)) (K k) :=
    ProperArc.disjoint_ofTurnIoo _ _ _ _ (hu.antitone hkn) (by linarith [hua (n + 1), hua' k])
  refine ⟨K, fun k n hkn ↦ hkn.lt_or_gt.elim (fun h ↦ (key k n h).symm) (key n k), fun n ↦ ?_⟩
  rw [ProperArc.coe_ofTurnIoo]
  exact image_mono (Ioo_subset_Ioo (hua _).le (hua' _))

/-- Over the turns from `a` to `a'` there is a sequence of pairs `g n`, `g' n` that are together
orthonormal for the real inner product and square summably close to complex pairs.
Auxiliary to `module: split-rotation.exists` -/
theorem exists_almost_complex_pairs {a a' : ℝ} (h : a < a') (h' : a' < a + 1) :
    ∃ g g' : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ n, g n ∈ majoranaSpace (circleTurnPoint '' Ioo a a') ∧
        g' n ∈ majoranaSpace (circleTurnPoint '' Ioo a a')) ∧
      (∀ m n, (inner ℂ (g m) (g n)).re = if m = n then 1 else 0) ∧
      (∀ m n, (inner ℂ (g' m) (g' n)).re = if m = n then 1 else 0) ∧
      (∀ m n, (inner ℂ (g m) (g' n)).re = 0) ∧
      Summable fun n ↦ ‖Complex.I • g n - g' n‖ ^ 2 := by
  obtain ⟨K, hK, hKa⟩ := exists_arcs h h'
  choose g hg g' hg' hg₁ hg₁' hgg' hd using fun n : ℕ ↦
    exists_almost_complex_pair (K n) (ε := (1 / 2) ^ n) (by positivity)
  have hself {x : lp (fun _ : ℕ ↦ ℂ) 2} (hx : ‖x‖ = 1) : (inner ℂ x x).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    simp
  have hmono (n : ℕ) : majoranaSpace (K n : Set (OnePoint ℝ)) ≤
      majoranaSpace (circleTurnPoint '' Ioo a a') :=
    majoranaSpace_mono (by rw [sdiff_eq_empty.mpr (hKa n)]; exact finite_empty)
  refine ⟨g, g', fun n ↦ ⟨hmono n (hg n), hmono n (hg' n)⟩, fun m n ↦ ?_, fun m n ↦ ?_,
    fun m n ↦ ?_, ?_⟩
  · split_ifs with hmn
    · exact hmn ▸ hself (hg₁ m)
    · exact re_inner_eq_zero_of_disjoint_arcs (hK hmn) (hg m) (hg n)
  · split_ifs with hmn
    · exact hmn ▸ hself (hg₁' m)
    · exact re_inner_eq_zero_of_disjoint_arcs (hK hmn) (hg' m) (hg' n)
  · rcases eq_or_ne m n with rfl | hmn
    · exact hgg' m
    · exact re_inner_eq_zero_of_disjoint_arcs (hK hmn) (hg m) (hg' n)
  · refine (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).of_nonneg_of_le (fun n ↦ sq_nonneg _) fun n ↦ ?_
    calc ‖Complex.I • g n - g' n‖ ^ 2 ≤ ((1 / 2) ^ n) ^ 2 := by gcongr; exact (hd n).le
      _ = (1 / 4) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- The absorption of a second copy of the one-particle space moves only vectors localised over the
turns from `a` to `a'`. -/
private theorem exists_arc_absorption {a a' : ℝ} (h : a < a') (h' : a' < a + 1) :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ L : ProperArc, Disjoint (L : Set (OnePoint ℝ)) (circleTurnPoint '' Ioo a a') →
        ∀ x ∈ majoranaSpace (L : Set (OnePoint ℝ)), T x = WithLp.toLp 2 (x, 0)) ∧
      Summable fun n ↦
        ‖T (ell2Basis ℕ n) + Complex.I • T (Complex.I • ell2Basis ℕ n)‖ ^ 2 := by
  obtain ⟨g, g', hg, h₁, h₂, h₃, hsum⟩ := exists_almost_complex_pairs h h'
  obtain ⟨T, hT, hTs⟩ := exists_absorption (ell2Basis ℕ) g g' h₁ h₂ h₃ hsum
  refine ⟨T, fun L hL x hx ↦ hT x fun n ↦ ?_, hTs⟩
  rw [← ProperArc.coe_ofTurnIoo a a' h h'] at hL hg
  exact ⟨re_inner_eq_zero_of_disjoint_arcs hL.symm (hg n).1 hx,
    re_inner_eq_zero_of_disjoint_arcs hL.symm (hg n).2 hx⟩

/-! ### The angle and the rotation -/

/-- There is a smooth function of the turn that is `0` off the arc over `(a, b)` and `π / 2` on the
arc over `(a', b')`. -/
private theorem exists_angle {a a' b' b : ℝ} (ha : a < a') (hab : a' < b') (hb : b' < b)
    (hba : b < a + 1) :
    ∃ α : C(AddCircle (1 : ℝ), ℝ), ContDiff ℝ ∞ (fun t : ℝ ↦ α t) ∧
      (∀ t, circleTurnPoint_periodic.lift t ∉ circleTurnPoint '' Ioo a b → α t = 0) ∧
      ∀ t, circleTurnPoint_periodic.lift t ∈ circleTurnPoint '' Ioo a' b' → α t = Real.pi / 2 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨β, hβ, hper, hβ₁, hβ₀⟩ := exists_contDiff_periodic_plateau ha hab.le hb hba
  have hper' : Function.Periodic (fun t ↦ Real.pi / 2 * β t) 1 := fun t ↦ by simp only [hper t]
  refine ⟨⟨hper'.lift, (continuous_const.mul hβ.continuous).quotient_lift _⟩,
    contDiff_const.mul hβ, fun t ht ↦ ?_, fun t ⟨u, hu, hut⟩ ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := AddCircle.coe_image_Ioc_eq (1 : ℝ) a ▸ mem_univ t
    have hbs : b ≤ s := not_lt.mp fun h ↦ ht ⟨s, ⟨hs.1, h⟩, rfl⟩
    exact mul_eq_zero_of_right _ (hβ₀ s ⟨hbs, hs.2⟩)
  · obtain rfl : (u : AddCircle (1 : ℝ)) = t := circleTurnPoint_lift_injective hut
    change Real.pi / 2 * β u = _
    rw [hβ₁ u ⟨hu.1.le, hu.2.le⟩, mul_one]

/-- Commuting symmetric operators `C` and `S` with `C² + S² = 1` whose antilinear parts are
Hilbert–Schmidt give a rotation of the sum of two copies whose antilinear part is
Hilbert–Schmidt. -/
private theorem exists_rotation_summable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) {C S : H →L[ℝ] H}
    (hC : ∀ x y, inner ℝ (C x) y = inner ℝ x (C y)) (hS : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y))
    (hCS : ∀ x, C (S x) = S (C x)) (h1 : ∀ x, C (C x) + S (S x) = x)
    (hCe : Summable fun n ↦ ‖C (e n) + Complex.I • C (Complex.I • e n)‖ ^ 2)
    (hSe : Summable fun n ↦ ‖S (e n) + Complex.I • S (Complex.I • e n)‖ ^ 2) :
    ∃ Q : WithLp 2 (H × H) ≃ₗᵢ[ℝ] WithLp 2 (H × H),
      (∀ u v, Q (.toLp 2 (u, v)) = .toLp 2 (C u - S v, S u + C v)) ∧
      ∃ d : HilbertBasis (ℕ ⊕ ℕ) ℂ (WithLp 2 (H × H)),
        Summable fun k ↦ ‖Q (d k) + Complex.I • Q (Complex.I • d k)‖ ^ 2 := by
  obtain ⟨Q, hQ⟩ := LinearMap.IsSymmetric.exists_rotation (C := (C : H →ₗ[ℝ] H))
    (S := (S : H →ₗ[ℝ] H)) hC hS hCS h1
  replace hQ (u v : H) : Q (.toLp 2 (u, v)) = .toLp 2 (C u - S v, S u + C v) := hQ u v
  obtain ⟨d, hd, hd'⟩ := e.exists_prod e
  refine ⟨Q, hQ, d, Summable.sum _ ((hCe.add hSe).congr fun n ↦ ?_)
    ((hCe.add hSe).congr fun n ↦ ?_)⟩
  · have h₁ : Q (d (.inl n)) = .toLp 2 (C (e n), S (e n)) := by simp [hd, hQ]
    have h₂ : Q (Complex.I • d (.inl n)) =
        .toLp 2 (C (Complex.I • e n), S (Complex.I • e n)) := by
      rw [hd, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero, hQ]
      simp
    rw [Function.comp_apply, h₁, h₂, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  · have h₁ : Q (d (.inr n)) = .toLp 2 (-S (e n), C (e n)) := by simp [hd', hQ]
    have h₂ : Q (Complex.I • d (.inr n)) =
        .toLp 2 (-S (Complex.I • e n), C (Complex.I • e n)) := by
      rw [hd', ← WithLp.toLp_smul, Prod.smul_mk, smul_zero, hQ]
      simp
    have h₃ : -S (e n) + Complex.I • -S (Complex.I • e n) =
        -(S (e n) + Complex.I • S (Complex.I • e n)) := by rw [smul_neg, neg_add]
    rw [Function.comp_apply, h₁, h₂, WithLp.prod_norm_sq_eq_of_L2, add_comm, ← norm_neg (S _ + _),
      ← h₃]
    rfl

/-- The rotation through the angle `α`. -/
private theorem exists_rotation {a a' b' b : ℝ} (ha : a < a') (hab : a' < b') (hb : b' < b)
    (hba : b < a + 1) :
    ∃ Q : WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) ≃ₗᵢ[ℝ]
        WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ S, Disjoint S (circleTurnPoint '' Ioo a b) →
        ∀ x ∈ majoranaSpace S, Q (.toLp 2 (x, 0)) = .toLp 2 (x, 0)) ∧
      (∀ x ∈ majoranaSpace (circleTurnPoint '' Ioo a' b'),
        Q (.toLp 2 (x, 0)) = .toLp 2 (0, x)) ∧
      ∃ d : HilbertBasis (ℕ ⊕ ℕ) ℂ (WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2)),
        Summable fun k ↦ ‖Q (d k) + Complex.I • Q (Complex.I • d k)‖ ^ 2 := by
  obtain ⟨M, h1, hmul, hadd, hsymm, -, hval, -, hsum⟩ := exists_turnMultiplication
  obtain ⟨α, hα, hα₀, hα₁⟩ := exists_angle ha hab hb hba
  let c : C(AddCircle (1 : ℝ), ℝ) := ⟨fun t ↦ Real.cos (α t), by fun_prop⟩
  let s : C(AddCircle (1 : ℝ), ℝ) := ⟨fun t ↦ Real.sin (α t), by fun_prop⟩
  have hcs : c * c + s * s = 1 := ContinuousMap.ext fun t ↦ by
    simpa [c, s, sq] using Real.cos_sq_add_sin_sq (α t)
  have hα' : ContDiff ℝ 2 fun t : ℝ ↦ α t := hα.of_le (by simp)
  have hcomm (x) : M c (M s x) = M s (M c x) := by rw [← hmul, ← hmul, mul_comm]
  have hone (x) : M c (M c x) + M s (M s x) = x := by rw [← hmul, ← hmul, ← hadd, hcs, h1]
  obtain ⟨Q, hQ, hd⟩ := exists_rotation_summable (ell2Basis ℕ) (hsymm c) (hsymm s) hcomm hone
    (hsum c hα'.cos) (hsum s hα'.sin)
  refine ⟨Q, fun S hS x hx ↦ (hQ x 0).trans (congrArg (WithLp.toLp 2) ?_),
    fun x hx ↦ (hQ x 0).trans (congrArg (WithLp.toLp 2) ?_), hd⟩
  · have hα₂ (t) (ht : circleTurnPoint_periodic.lift t ∈ S) : α t = 0 :=
      hα₀ t (disjoint_left.mp hS ht)
    have h₁ : M c x = (1 : ℝ) • x :=
      hval c S 1 (fun t ht ↦ (congrArg Real.cos (hα₂ t ht)).trans Real.cos_zero) x hx
    have h₂ : M s x = (0 : ℝ) • x :=
      hval s S 0 (fun t ht ↦ (congrArg Real.sin (hα₂ t ht)).trans Real.sin_zero) x hx
    change (M c x - M s 0, M s x + M c 0) = (x, 0)
    rw [h₁, h₂, map_zero, map_zero, one_smul, zero_smul, sub_zero, add_zero]
  · have h₁ : M c x = (0 : ℝ) • x := hval c _ 0
      (fun t ht ↦ (congrArg Real.cos (hα₁ t ht)).trans Real.cos_pi_div_two) x hx
    have h₂ : M s x = (1 : ℝ) • x := hval s _ 1
      (fun t ht ↦ (congrArg Real.sin (hα₁ t ht)).trans Real.sin_pi_div_two) x hx
    change (M c x - M s 0, M s x + M c 0) = (0, x)
    rw [h₁, h₂, map_zero, map_zero, one_smul, zero_smul, sub_zero, add_zero]

/-- **The split rotation.** Let `J` be an arc compactly inside the arc `I`. Then there is a
real-linear isometry `R` of the one-particle space of the real fermion onto the sum of two copies of
it that sends a vector `x` to `(x, 0)` if it is localised in the complementary arc of `I` and to
`(0, x)` if it is localised in `J`, and whose antilinear part is Hilbert–Schmidt.
`module: split-rotation.exists` -/
theorem exists_split_rotation {I J : ProperArc} (hJ : J.CompactlyInside I) :
    ∃ R : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ x ∈ majoranaSpace (I.compl : Set (OnePoint ℝ)), R x = WithLp.toLp 2 (x, 0)) ∧
      (∀ x ∈ majoranaSpace (J : Set (OnePoint ℝ)), R x = WithLp.toLp 2 (0, x)) ∧
      ∀ (ι : Type) (e : HilbertBasis ι ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
        Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2 := by
  obtain ⟨a, a', b', b, ha, hab, hb, hba, hJ', hI⟩ := hJ.exists_turns
  obtain ⟨T, hT, hTs⟩ := exists_arc_absorption ha (hab.trans (hb.trans hba))
  obtain ⟨Q, hQ, hQ', d, hQs⟩ := exists_rotation ha hab hb hba
  have hIc : Disjoint (I.compl : Set (OnePoint ℝ)) (circleTurnPoint '' Ioo a b) := by
    rw [← hI]
    exact I.disjoint_compl.symm
  have hJa : Disjoint (J : Set (OnePoint ℝ)) (circleTurnPoint '' Ioo a a') := by
    have := ProperArc.disjoint_ofTurnIoo ha (hab.trans (hb.trans hba)) hab
      (by linarith) le_rfl (by linarith)
    rw [ProperArc.coe_ofTurnIoo, ProperArc.coe_ofTurnIoo] at this
    exact hJ' ▸ this.symm
  refine ⟨T.trans Q, fun x hx ↦ ?_, fun x hx ↦ ?_, fun ι e ↦ ?_⟩
  · rw [LinearIsometryEquiv.trans_apply, hT I.compl
      (hIc.mono_right (image_mono (Ioo_subset_Ioo_right (hab.trans hb).le))) x hx, hQ _ hIc x hx]
  · rw [LinearIsometryEquiv.trans_apply, hT J hJa x hx, hQ' x (hJ' ▸ hx)]
  · have h := summable_antilinear_comp (ell2Basis ℕ) d
      T.toLinearIsometry.toContinuousLinearMap Q.toLinearIsometry.toContinuousLinearMap hTs hQs
    exact summable_norm_sq_iff_tsum_eNorm_sq_ne_top.mpr <|
      (tsum_enorm_antilinear_eq e (ell2Basis ℕ)
        (T.trans Q).toLinearIsometry.toContinuousLinearMap).trans_ne
      (summable_norm_sq_iff_tsum_eNorm_sq_ne_top.mp h)

end CftAnyons
