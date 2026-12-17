/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Modes.RatioBankRules
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Routing and contraction of modes by the ratio bank

Near each Fermi point `± n / 4` the bank of any ratio moves a mode to a single mode at the same
label distance from the Fermi point. The angular distance of every output mode of a mode `j` to the
nearer Fermi point is at most that of `j` times a factor less than `1` that depends only on `a / b`.
-/

@[expose] public section

open scoped InnerProductSpace Real

namespace CftAnyons.RatioBank

variable (d : RatioBank)

/-- Exact routing. For a label `j ∈ ℤ + α` with `h ≤ j ≤ 2 a - h` the bank sends the coarse plane
wave of label `j` to the fine plane wave of label `j + D`, and for `-2 a + h ≤ j ≤ -h` to the fine
plane wave of label `j - D`. `map_planeWave_fermi` is the same statement in Fermi coordinates.
`module: ratio-bank-routing.route` -/
theorem map_planeWave_of_routed (α j : ℝ) (hj : ∃ k : ℤ, j = k + α) :
    (d.width ≤ j → j ≤ 2 * d.a - d.width →
      d.map α (d.coarse (planeWaveVec (4 * d.a) j)) = planeWaveVec (4 * d.b) (j + d.shift)) ∧
    (-2 * d.a + d.width ≤ j → j ≤ -d.width →
      d.map α (d.coarse (planeWaveVec (4 * d.a) j)) = planeWaveVec (4 * d.b) (j - d.shift)) := by
  obtain ⟨k, hk⟩ := hj
  have hD := d.cast_shift
  constructor <;> intro h₁ h₂
  · rcases le_or_gt j d.a with ha | ha
    · simpa using d.map_coarse_planeWave_of_ge 0 ⟨k, hk⟩ h₁ ha
    · have h := d.map_coarse_planeWave_of_le 1 (α := α) (j := j - 2 * d.a)
        ⟨k - 2 * d.a, by push_cast; linarith⟩ (by linarith) (by linarith)
      rwa [show j - 2 * d.a + 2 * ((1 : Fin 2) : ℕ) * d.a = j by simp,
        show j - 2 * d.a - d.shift + 2 * ((1 : Fin 2) : ℕ) * d.b = j + d.shift by
          rw [Fin.val_one, Nat.cast_one]; linarith] at h
  · rcases lt_or_ge (-d.a : ℝ) j with ha | ha
    · simpa using d.map_coarse_planeWave_of_le 0 ⟨k, hk⟩ ha h₂
    · have h := d.map_coarse_planeWave_of_ge 1 (α := α) (j := j + 2 * d.a)
        ⟨k + 2 * d.a, by push_cast; linarith⟩ (by linarith) (by linarith)
      rwa [show j + 2 * d.a + 2 * ((1 : Fin 2) : ℕ) * d.a = j + (1 : ℤ) * (4 * d.a : ℕ) by
          rw [Fin.val_one]; push_cast; ring,
        show j + 2 * d.a + d.shift + 2 * ((1 : Fin 2) : ℕ) * d.b =
            j - d.shift + (1 : ℤ) * (4 * d.b : ℕ) by
          rw [Fin.val_one]; push_cast; linarith,
        Modes.planeWaveVec_add_int_mul, Modes.planeWaveVec_add_int_mul] at h

/-- Exact routing in Fermi coordinates. For `|x| ≤ a - h` the coarse mode at `± a + x` goes to the
fine mode at `± b + x`. `module: ratio-bank-routing.route` -/
theorem map_planeWave_fermi (α x : ℝ) (hx : |x| ≤ d.a - d.width) :
    ((∃ k : ℤ, d.a + x = k + α) →
      d.map α (d.coarse (planeWaveVec (4 * d.a) (d.a + x))) = planeWaveVec (4 * d.b) (d.b + x)) ∧
    ((∃ k : ℤ, -d.a + x = k + α) →
      d.map α (d.coarse (planeWaveVec (4 * d.a) (-d.a + x))) =
        planeWaveVec (4 * d.b) (-d.b + x)) := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  have hD := d.cast_shift
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [(d.map_planeWave_of_routed α _ h).1 (by linarith) (by linarith)]
    congr 1; linarith
  · rw [(d.map_planeWave_of_routed α _ h).2 (by linarith) (by linarith)]
    congr 1; linarith

/-- The distance to the Fermi points of a ring of `4 * c` sites is periodic with period `2 * c`. -/
private theorem infDist_add (c x : ℝ) (m : ℤ) :
    Metric.infDist (x + m * (2 * c)) {y | ∃ k : ℤ, y = c + k * (2 * c)} =
      Metric.infDist x {y | ∃ k : ℤ, y = c + k * (2 * c)} := by
  let e := IsometryEquiv.addRight ((m : ℝ) * (2 * c))
  have he : e '' {y | ∃ k : ℤ, y = c + k * (2 * c)} = {y | ∃ k : ℤ, y = c + k * (2 * c)} := by
    ext y
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k + m, by simp only [e, IsometryEquiv.addRight_apply]; push_cast; ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k - m, rfl⟩, by simp only [e, IsometryEquiv.addRight_apply]; push_cast; ring⟩
  conv_lhs => rw [← he]
  exact Metric.infDist_image e.isometry

/-- A label within the window `[-c, c]` has distance at least `c - |x|` to the Fermi points. -/
private theorem le_infDist {c x : ℝ} (hc : 0 < c) :
    c - |x| ≤ Metric.infDist x {y | ∃ k : ℤ, y = c + k * (2 * c)} := by
  have hmem : c ∈ {y | ∃ k : ℤ, y = c + k * (2 * c)} := ⟨0, by simp⟩
  refine (Metric.le_infDist ⟨c, hmem⟩).mpr ?_
  rintro _ ⟨k, rfl⟩
  have h : c ≤ |c + k * (2 * c)| := by
    rw [show c + k * (2 * c) = c * (2 * k + 1 : ℤ) by push_cast; ring, abs_mul, abs_of_pos hc]
    have : (1 : ℝ) ≤ |((2 * k + 1 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (by omega)
    nlinarith
  rw [dist_comm, Real.dist_eq]
  linarith [abs_sub_abs_le_abs_sub (c + k * (2 * c)) x]

/-- The elementary facts on the ratio `u = a / b` and the factor `(5 - u) / (3 + u)`, which is
`(a + h) / (a - h)`. -/
private theorem ratio_facts :
    0 < (d.a / d.b : ℝ) ∧ (d.a / d.b : ℝ) < 1 ∧
      1 ≤ (5 - (d.a / d.b : ℝ)) / (3 + d.a / d.b) ∧
      (5 - (d.a / d.b : ℝ)) / (3 + d.a / d.b) * (d.a - d.width) = d.a + d.width := by
  have ha : (0 : ℝ) < d.a := mod_cast NeZero.pos d.a
  have hb : (0 : ℝ) < d.b := mod_cast NeZero.pos d.b
  have hab : (d.a : ℝ) < d.b := mod_cast d.a_lt_b
  have hu : (0 : ℝ) < d.a / d.b := by positivity
  have hu' : (d.a / d.b : ℝ) < 1 := (div_lt_one hb).mpr hab
  refine ⟨hu, hu', (one_le_div (by linarith)).mpr (by linarith), ?_⟩
  rw [width, cast_shift]
  field_simp
  ring

/-- A nonzero matrix element of the bank between plane waves comes from one of the two terms of
(B1), with a nonzero coefficient. -/
private theorem exists_of_inner_ne_zero {α j q : ℝ} (hj : ∃ k : ℤ, j = k + α)
    (hq : ∃ k : ℤ, q = k + α)
    (h : ⟪planeWaveVec (4 * d.b) q, d.map α (d.coarse (planeWaveVec (4 * d.a) j))⟫_ℂ ≠ 0) :
    ∃ x : ℝ, -d.a < x ∧ x ≤ d.a ∧ (∃ m : ℤ, j = x + m * (2 * d.a)) ∧
      ((x < d.width ∧ ∃ m : ℤ, q = x - d.shift + m * (2 * d.b)) ∨
        (-d.width < x ∧ ∃ m : ℤ, q = x + d.shift + m * (2 * d.b))) := by
  have ha : (0 : ℝ) < d.a := mod_cast NeZero.pos d.a
  obtain ⟨m, ⟨hx₁, hx₂⟩, -⟩ :=
    existsUnique_sub_zsmul_mem_Ioc (by positivity : (0 : ℝ) < 2 * d.a) j (-d.a)
  rw [zsmul_eq_mul] at hx₁ hx₂
  obtain ⟨x, rfl⟩ : ∃ x, j = x + m * (2 * d.a) := ⟨j - m * (2 * d.a), by ring⟩
  rw [add_sub_cancel_right] at hx₁ hx₂
  replace hx₂ : x ≤ d.a := by linarith
  obtain ⟨k, hk⟩ := hj
  have hx : ∃ k : ℤ, x = k + α := ⟨k - m * (2 * d.a), by push_cast; linarith⟩
  obtain ⟨n, δ, rfl⟩ : ∃ (n : ℤ) (δ : Fin 2), m = 2 * n + (δ : ℕ) := by
    obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' m
    · exact ⟨n, 0, by simp⟩
    · exact ⟨n, 1, by simp⟩
  refine ⟨x, hx₁, hx₂, ⟨_, rfl⟩, ?_⟩
  rw [show x + ((2 * n + (δ : ℕ) : ℤ) : ℝ) * (2 * d.a) =
      x + 2 * (δ : ℕ) * d.a + n * (4 * d.a : ℕ) by push_cast; ring,
    Modes.planeWaveVec_add_int_mul, d.map_coarse_planeWave δ hx hx₁ hx₂, inner_add_right,
    inner_smul_right, inner_smul_right] at h
  have key {y : ℝ} (hy : ∃ k : ℤ, y = k + α)
      (h : ⟪planeWaveVec (4 * d.b) q, planeWaveVec (4 * d.b) (y + 2 * (δ : ℕ) * d.b)⟫_ℂ ≠ 0) :
      ∃ m : ℤ, q = y + m * (2 * d.b) := by
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨l, hl⟩ := Modes.exists_eq_add_int_mul_of_inner_ne_zero _ (α := α)
      ⟨k + 2 * (δ : ℕ) * d.b, by push_cast; ring⟩ hq h
    exact ⟨δ + 2 * l, by rw [hl]; push_cast; ring⟩
  obtain ⟨k, hk⟩ := hx
  by_cases h₁ : (Real.cos (d.angle x) : ℂ) *
      ⟪planeWaveVec (4 * d.b) q, planeWaveVec (4 * d.b) (x - d.shift + 2 * (δ : ℕ) * d.b)⟫_ℂ = 0
  · rw [h₁, zero_add] at h
    refine Or.inr ⟨?_, key ⟨k + d.shift, by push_cast; linarith⟩ (right_ne_zero_of_mul h)⟩
    by_contra! hle
    simp [d.angle_of_le hle] at h
  · refine Or.inl ⟨?_, key ⟨k - d.shift, by push_cast; linarith⟩ (right_ne_zero_of_mul h₁)⟩
    by_contra! hle
    simp [d.angle_of_ge hle] at h₁

/-- Contraction. With `u = a / b` and `ϱ(u) = u (5 - u) / (3 + u)`, the factor `ϱ(u)` is less than
`1`. If the fine mode `q` occurs in the image of the coarse mode `j`, its angular distance to the
nearer Fermi point of the fine ring is at most `ϱ(u)` times that of `j` on the coarse ring. The
labels are arbitrary elements of `ℤ + α`. The Fermi points of a ring of `n` sites are the labels
`± n / 4` modulo `n`, which form the set `n / 4 + (n / 2) ℤ`.
`module: ratio-bank-routing.contraction` -/
theorem fermiDist_le (α : ℝ) :
    let u : ℝ := d.a / d.b
    u * (5 - u) / (3 + u) < 1 ∧
      ∀ j q : ℝ, (∃ k : ℤ, j = k + α) → (∃ k : ℤ, q = k + α) →
        ⟪planeWaveVec (4 * d.b) q, d.map α (d.coarse (planeWaveVec (4 * d.a) j))⟫_ℂ ≠ 0 →
          2 * π / (4 * d.b) *
              Metric.infDist q {x | ∃ k : ℤ, x = 4 * d.b / 4 + k * (4 * d.b / 2)} ≤
            u * (5 - u) / (3 + u) * (2 * π / (4 * d.a) *
              Metric.infDist j {x | ∃ k : ℤ, x = 4 * d.a / 4 + k * (4 * d.a / 2)}) := by
  intro u
  obtain ⟨hu, hu', hr, hr'⟩ := d.ratio_facts
  change 0 < u at hu
  change u < 1 at hu'
  refine ⟨by rw [div_lt_one (by linarith)]; nlinarith, fun j q hj hq h ↦ ?_⟩
  have ha : (0 : ℝ) < d.a := mod_cast NeZero.pos d.a
  have hb : (0 : ℝ) < d.b := mod_cast NeZero.pos d.b
  have hw := d.width_lt_a
  have hw₀ := d.width_pos
  have hD := d.cast_shift
  set r : ℝ := (5 - u) / (3 + u)
  rw [show (4 * d.b / 4 : ℝ) = d.b by ring, show (4 * d.b / 2 : ℝ) = 2 * d.b by ring,
    show (4 * d.a / 4 : ℝ) = d.a by ring, show (4 * d.a / 2 : ℝ) = 2 * d.a by ring]
  suffices hs : Metric.infDist q {x | ∃ k : ℤ, x = d.b + k * (2 * d.b)} ≤
      r * Metric.infDist j {x | ∃ k : ℤ, x = d.a + k * (2 * d.a)} by
    calc _ ≤ 2 * π / (4 * d.b) * (r * Metric.infDist j {x | ∃ k : ℤ, x = d.a + k * (2 * d.a)}) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by simp only [u, r]; field_simp
  obtain ⟨x, hx₁, hx₂, ⟨m, rfl⟩, ⟨hx, n, rfl⟩ | ⟨hx, n, rfl⟩⟩ := d.exists_of_inner_ne_zero hj hq h
  · rw [infDist_add, infDist_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_infDist ha) (by linarith))
    have hmem : (-d.b : ℝ) ∈ {y : ℝ | ∃ k : ℤ, y = d.b + k * (2 * d.b)} := ⟨-1, by push_cast; ring⟩
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    rw [Real.dist_eq, show x - d.shift - -d.b = d.a + x by linarith, abs_of_pos (by linarith)]
    rcases abs_cases x with ⟨hx', _⟩ | ⟨hx', _⟩ <;> rw [hx'] <;> nlinarith
  · rw [infDist_add, infDist_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_infDist ha) (by linarith))
    have hmem : (d.b : ℝ) ∈ {y : ℝ | ∃ k : ℤ, y = d.b + k * (2 * d.b)} := ⟨0, by simp⟩
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    rw [Real.dist_eq, show x + d.shift - d.b = -(d.a - x) by linarith, abs_neg,
      abs_of_nonneg (by linarith)]
    rcases abs_cases x with ⟨hx', _⟩ | ⟨hx', _⟩ <;> rw [hx'] <;> nlinarith

end CftAnyons.RatioBank
