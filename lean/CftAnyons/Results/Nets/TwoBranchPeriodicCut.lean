/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PeriodicMajoranaRing
public import CftAnyons.Defs.TwoBranchSpace
import CftAnyons.ForMathlib.Ell2Shift
import CftAnyons.Results.Nets.RamondOneParticle

/-!
# Two antiperiodic functions, cut and continued periodically

The cut of one antiperiodic function is a periodic function, whose mean value is real. So the cut of
one branch is not onto. For two branches the two mean values fill one complex coordinate, and the
cut is onto.

## Main results

* `CftAnyons.exists_isTwoBranchPeriodicCut_iff`: the cut of two branches is a real-linear isometry
  onto.
* `CftAnyons.IsTwoBranchPeriodicCut.exists_eq_smul`: on the vectors localised in an arc, the cuts
  at two points outside the arc agree up to one sign.
-/

@[expose] public section

namespace CftAnyons

/-- The rearrangement of the two coordinates of energy zero. A real-linear isometry of the space of
two branches onto its sum with `ℂ` takes the real parts of the two entries at `0` to the entry
`(0, 0)` and their imaginary parts to the summand `ℂ`. It shifts the other entries of the second
branch by one. Auxiliary to `module: two-branch-periodic-cut.map` -/
theorem exists_zeroMode_rearrangement :
    ∃ Φ : TwoBranchL2 ≃ₗᵢ[ℝ] WithLp 2 (TwoBranchL2 × ℂ), ∀ p,
      (Φ p).fst.fst 0 = (p.fst 0).re - Complex.I * (p.snd 0).re ∧
      (∀ m, 1 ≤ m → (Φ p).fst.fst m = p.fst m) ∧ (∀ m, (Φ p).fst.snd m = p.snd (m + 1)) ∧
      (Φ p).snd = (p.fst 0).im + Complex.I * (p.snd 0).im := by
  obtain ⟨T, hT⟩ := exists_ell2_shift
  let S (x : lp (fun _ : ℕ ↦ ℂ) 2) (w : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 := T.symm (.toLp 2 (x, w))
  have hS₀ (x w) : S x w 0 = w := by
    rw [← (hT _).1, T.apply_symm_apply]; rfl
  have hS₁ (x w) (n : ℕ) : S x w (n + 1) = x n := by
    rw [← (hT _).2, T.apply_symm_apply]; rfl
  have hSn (x w) : ‖S x w‖ ^ 2 = ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [T.symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hTn (x) : ‖x‖ ^ 2 = ‖(T x).fst‖ ^ 2 + ‖x 0‖ ^ 2 := by
    rw [← (hT x).1, ← WithLp.prod_norm_sq_eq_of_L2, T.norm_map]
  let L : TwoBranchL2 →ₗ[ℝ] WithLp 2 (TwoBranchL2 × ℂ) :=
    { toFun p := .toLp 2 (.toLp 2 (S (T p.fst).fst ((p.fst 0).re - Complex.I * (p.snd 0).re),
        (T p.snd).fst), (p.fst 0).im + Complex.I * (p.snd 0).im)
      map_add' p q := by
        refine congrArg (WithLp.toLp 2) (Prod.ext (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)) ?_)
        · refine (congrArg T.symm (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_))).trans
            (T.symm.map_add _ _)
          · simp
          · simp; ring
        · simp
        · simp; ring
      map_smul' a p := by
        refine congrArg (WithLp.toLp 2) (Prod.ext (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)) ?_)
        · refine (congrArg T.symm (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_))).trans
            (T.symm.map_smul (a : ℂ) _)
          · change (T ((a : ℂ) • p.fst)).fst = (a : ℂ) • (T p.fst).fst
            rw [T.map_smul, WithLp.smul_fst]
          · simp; ring
        · exact congrArg WithLp.fst (T.map_smul (a : ℂ) p.snd)
        · simp; ring }
  have hsq (r s : ℝ) : ‖(r : ℂ) - Complex.I * s‖ ^ 2 = r ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq' (r s : ℝ) : ‖(r : ℂ) + Complex.I * s‖ ^ 2 = r ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq₀ (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hL (p) : ‖L p‖ = ‖p‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 p,
      hTn p.fst, hTn p.snd]
    change ‖S _ _‖ ^ 2 + ‖(T p.snd).fst‖ ^ 2 +
      ‖((p.fst 0).im : ℂ) + Complex.I * (p.snd 0).im‖ ^ 2 = _
    rw [hSn, hsq, hsq', hsq₀ (p.fst 0), hsq₀ (p.snd 0)]
    ring
  have hLs : Function.Surjective L := fun v ↦ by
    obtain ⟨u, z, w, rfl⟩ : ∃ u z w, v = .toLp 2 (.toLp 2 (u, z), w) :=
      ⟨v.fst.fst, v.fst.snd, v.snd, rfl⟩
    refine ⟨.toLp 2 (S (T u).fst ⟨(u 0).re, w.re⟩, S z ⟨-(u 0).im, w.im⟩), ?_⟩
    refine congrArg (WithLp.toLp 2) (Prod.ext (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)) ?_)
    · refine (LinearIsometryEquiv.symm_apply_eq T).mpr (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_))
      · simp [S]
      · change ((S _ _ 0).re : ℂ) - Complex.I * (S _ _ 0).re = (T u).snd
        rw [hS₀, hS₀, (hT u).1]
        apply Complex.ext <;> simp
    · simp [S]
    · change ((S _ _ 0).im : ℂ) + Complex.I * (S _ _ 0).im = w
      rw [hS₀, hS₀]
      apply Complex.ext <;> simp
  refine ⟨.ofSurjective ⟨L, hL⟩ hLs, fun p ↦ ⟨hS₀ _ _, fun m hm ↦ ?_, (hT _).2, rfl⟩⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (hS₁ _ _ n).trans ((hT _).2 n)

/-- The periodic vector of two branches is the rearrangement of the periodic vectors `y` and `z` of
the two branches, and nothing is left in the summand `ℂ`.
Auxiliary to `module: two-branch-periodic-cut.map` -/
theorem isTwoBranchPeriodicCut_iff_rearrangement
    {Φ : TwoBranchL2 ≃ₗᵢ[ℝ] WithLp 2 (TwoBranchL2 × ℂ)}
    (hΦ : ∀ p, (Φ p).fst.fst 0 = (p.fst 0).re - Complex.I * (p.snd 0).re ∧
      (∀ m, 1 ≤ m → (Φ p).fst.fst m = p.fst m) ∧ (∀ m, (Φ p).fst.snd m = p.snd (m + 1)) ∧
      (Φ p).snd = (p.fst 0).im + Complex.I * (p.snd 0).im)
    {a : ℝ} {p q : TwoBranchL2} {y z : lp (fun _ : ℕ ↦ ℂ) 2}
    (hy : IsRamondCut a (star p.fst) y) (hz : IsRamondCut a p.snd z) :
    IsTwoBranchPeriodicCut a p q ↔ Φ (.toLp 2 (star y, z)) = .toLp 2 (q, 0) := by
  obtain ⟨B, hB, hBr⟩ := exists_isRamondCut_iff a
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hΦ (.toLp 2 (star y, z))
  have hy₀ : (y 0).im = 0 := (hBr y).mp ⟨_, (hB _ _).mp hy⟩
  have hz₀ : (z 0).im = 0 := (hBr z).mp ⟨_, (hB _ _).mp hz⟩
  have hre {w : ℂ} (hw : w.im = 0) : (w.re : ℂ) = w := Complex.ext rfl (by simp [hw])
  replace h₀ : (Φ (.toLp 2 (star y, z))).fst.fst 0 = y 0 - Complex.I * z 0 := by
    rw [h₀]
    simp [lp.star_apply, hre hy₀, hre hz₀]
  replace h₃ : (Φ (.toLp 2 (star y, z))).snd = 0 := by
    rw [h₃]
    simp [lp.star_apply, hy₀, hz₀]
  constructor
  · rintro ⟨y', z', hy', hz', hq₀, hq₁, hq₂⟩
    obtain rfl : y' = y := ((hB _ _).mp hy').symm.trans ((hB _ _).mp hy)
    obtain rfl : z' = z := ((hB _ _).mp hz').symm.trans ((hB _ _).mp hz)
    refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)) h₃)
    · refine lp.ext (funext fun m ↦ ?_)
      obtain rfl | hm := Nat.eq_zero_or_pos m
      · exact h₀.trans hq₀.symm
      · exact (h₁ m hm).trans (hq₁ m hm).symm
    · exact lp.ext (funext fun m ↦ (h₂ m).trans (hq₂ m).symm)
  · intro h
    rw [h] at h₀ h₁ h₂
    exact ⟨y, z, hy, hz, h₀, h₁, h₂⟩

/-- **The cut of two branches is onto.** For every `a` the periodic vector of `p` cut at `a` is the
image of `p` under one real-linear isometry of the space of two branches onto itself.
`module: two-branch-periodic-cut.map` -/
theorem exists_isTwoBranchPeriodicCut_iff (a : ℝ) :
    ∃ R : TwoBranchL2 ≃ₗᵢ[ℝ] TwoBranchL2, ∀ p q, IsTwoBranchPeriodicCut a p q ↔ R p = q := by
  obtain ⟨Φ, hΦ⟩ := exists_zeroMode_rearrangement
  obtain ⟨B, hB, hBr⟩ := exists_isRamondCut_iff a
  let C : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2 := starₗᵢ ℝ
  let M : TwoBranchL2 →ₗᵢ[ℝ] TwoBranchL2 :=
    ((C.toLinearIsometry.comp B).comp C.toLinearIsometry).withLpProdMap 2 B
  have key (p q : TwoBranchL2) : IsTwoBranchPeriodicCut a p q ↔ Φ (M p) = .toLp 2 (q, 0) :=
    isTwoBranchPeriodicCut_iff_rearrangement hΦ ((hB _ _).mpr rfl) ((hB _ _).mpr rfl)
  have hsnd (p : TwoBranchL2) : (Φ (M p)).snd = 0 := by
    have h₀ (x) : (B x 0).im = 0 := (hBr _).mp ⟨x, rfl⟩
    rw [(hΦ _).2.2.2]
    change (((star (B (star p.fst)) 0).im : ℝ) : ℂ) + Complex.I * ((B p.snd 0).im : ℝ) = 0
    simp [lp.star_apply, h₀]
  have hfst (p : TwoBranchL2) : Φ (M p) = .toLp 2 ((Φ (M p)).fst, 0) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (hsnd p))
  let R : TwoBranchL2 →ₗᵢ[ℝ] TwoBranchL2 :=
    { toFun p := (Φ (M p)).fst
      map_add' p q := by simp
      map_smul' r p := by simp
      norm_map' p := by
        change ‖(Φ (M p)).fst‖ = ‖p‖
        rw [← WithLp.norm_toLp_fst 2 TwoBranchL2 ℂ, ← hfst, Φ.norm_map, M.norm_map] }
  have hR : Function.Surjective R := fun q ↦ by
    obtain ⟨v, hv⟩ := Φ.surjective (.toLp 2 (q, 0))
    have h := (hΦ v).2.2.2
    rw [hv] at h
    replace h : (0 : ℂ) = (v.fst 0).im + Complex.I * (v.snd 0).im := h
    obtain ⟨x, hx⟩ := (hBr (star v.fst)).mpr <| by
      simpa [lp.star_apply] using (congrArg Complex.re h).symm
    obtain ⟨x', hx'⟩ := (hBr v.snd).mpr <| by
      simpa using (congrArg Complex.im h).symm
    refine ⟨.toLp 2 (star x, x'), ?_⟩
    have hM : M (.toLp 2 (star x, x')) = v := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ hx')
      change star (B (star (star x))) = v.fst
      rw [star_star, hx, star_star]
    change (Φ (M _)).fst = q
    rw [hM, hv]; rfl
  refine ⟨.ofSurjective R hR, fun p q ↦ (key p q).trans ⟨fun h ↦ congrArg WithLp.fst h, ?_⟩⟩
  rintro rfl
  exact hfst p

/-- **The sign.** If the points at `a` and `a'` are outside the arc `I`, then the periodic vectors
of the vectors localised in `I`, cut at `a` and at `a'`, agree up to one sign.
`module: two-branch-periodic-cut.sign` -/
theorem IsTwoBranchPeriodicCut.exists_eq_smul (I : ProperArc) {a a' : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ)))
    (ha' : circleTurnPoint a' ∉ (I : Set (OnePoint ℝ))) :
    ∃ σ : ℤˣ, ∀ p ∈ twoBranchSpace (I : Set (OnePoint ℝ)), ∀ q q' : TwoBranchL2,
      IsTwoBranchPeriodicCut a p q → IsTwoBranchPeriodicCut a' p q' → q' = σ • q := by
  obtain ⟨σ, hσ⟩ := IsRamondCut.exists_eq_smul I ha ha'
  refine ⟨σ, ?_⟩
  rintro p ⟨hp₀, hp₁⟩ q q' ⟨y, z, hy, hz, h₀, h₁, h₂⟩ ⟨y', z', hy', hz', h₀', h₁', h₂'⟩
  obtain rfl := hσ _ hp₀ _ _ hy hy'
  obtain rfl := hσ _ hp₁ _ _ hz hz'
  refine WithLp.ofLp_injective 2
    (Prod.ext (lp.ext (funext fun m ↦ ?_)) (lp.ext (funext fun m ↦ ?_)))
  · change q'.fst m = (σ • q).fst m
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · obtain rfl | rfl := Int.units_eq_one_or σ <;> simp [h₀, h₀']; ring
    · obtain rfl | rfl := Int.units_eq_one_or σ <;> simp [h₁ m hm, h₁' m hm]
  · change q'.snd m = (σ • q).snd m
    obtain rfl | rfl := Int.units_eq_one_or σ <;> simp [h₂, h₂']

end CftAnyons
