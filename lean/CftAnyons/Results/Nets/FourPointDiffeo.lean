/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BoundedArc
public import CftAnyons.Defs.CircleDiffeo
import CftAnyons.Results.Nets.CircleDilations

/-! # Circle diffeomorphisms with prescribed values at finitely many points

A smooth diffeomorphism of the circle that fixes one point can take any increasing list of further
points to any other. So any two pairs of bounded arcs with disjoint closures are exchanged by a
diffeomorphism that fixes the point at infinity, up to the order within a pair. -/

@[expose] public section

open Set
open scoped ContDiff

namespace CftAnyons

/-- A point of `(l, c + 1)` can be moved to any other one by an affine contraction about a point `m`
on a compact part of the interval. -/
private theorem exists_contraction {l r z w : ℝ} (hz : z ∈ Ioo l r) (hw : w ∈ Ioo l r) :
    ∃ u m v s : ℝ, l < u ∧ u ≤ m ∧ m ≤ v ∧ v < r ∧ z ∈ Icc u v ∧ s ∈ Ioc (0 : ℝ) 1 ∧
      m + s * (z - m) = w := by
  obtain ⟨hz₁, hz₂⟩ := hz
  obtain ⟨hw₁, hw₂⟩ := hw
  rcases le_or_gt w z with h | h
  · have hm : 0 < z - (l + w) / 2 := by linarith
    refine ⟨(l + w) / 2, (l + w) / 2, z, (w - (l + w) / 2) / (z - (l + w) / 2), by linarith, le_rfl,
      by linarith, hz₂, ⟨by linarith, le_rfl⟩, ⟨div_pos (by linarith) hm, ?_⟩, ?_⟩
    · exact (div_le_one hm).2 (by linarith)
    · rw [div_mul_cancel₀ _ hm.ne']
      ring
  · have hm : 0 < (w + r) / 2 - z := by linarith
    refine ⟨z, (w + r) / 2, (w + r) / 2, ((w + r) / 2 - w) / ((w + r) / 2 - z), hz₁, by linarith,
      le_rfl, by linarith, ⟨le_rfl, by linarith⟩, ⟨div_pos (by linarith) hm, ?_⟩, ?_⟩
    · exact (div_le_one hm).2 (by linarith)
    · rw [← neg_sub ((w + r) / 2) z, mul_neg, div_mul_cancel₀ _ hm.ne']
      ring

/-- A diffeomorphism that fixes the arc from `c` to `l` and moves `z` to `w` on the rest of the
turn. -/
private theorem exists_circleDiffeo_move {c l z w : ℝ} (hcl : c ≤ l) (hz : z ∈ Ioo l (c + 1))
    (hw : w ∈ Ioo l (c + 1)) :
    ∃ (g : circleDiffeoGroup) (f : ℝ → ℝ), ContDiff ℝ ∞ f ∧ StrictMono f ∧
      (∀ t, f (t + 1) = f t + 1) ∧
      (∀ t, g.val (circleTurnPoint t) = circleTurnPoint (f t)) ∧ (∀ t ∈ Icc c l, f t = t) ∧
      f z = w := by
  obtain ⟨u, m, v, s, hlu, hum, hmv, hv, hzuv, hs, hzw⟩ := exists_contraction hz hw
  obtain ⟨F, h, hadd, hF, hh, hmono, hdil, hid, -⟩ :=
    exists_circleDiffeo_dilation hlu hum hmv hv (by linarith : c + 1 ≤ l + 1)
  refine ⟨h ⟨s, hs⟩, F s, hF.comp (contDiff_const.prodMk contDiff_id), hmono ⟨s, hs⟩, hadd s,
    hh ⟨s, hs⟩, fun t ht ↦ ?_, (hdil s z hzuv).trans hzw⟩
  have := hid s (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  linarith [hadd s t]

/-- **Interpolation by circle diffeomorphisms.** For two increasing lists of `n` points within one
turn from `c` there is a diffeomorphism whose lift fixes `c` and takes the first list to the second.
`module: four-point-diffeo.interpolate` -/
theorem exists_circleDiffeo_interpolate {n : ℕ} {c : ℝ} {x y : Fin n → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) (hx' : ∀ i, x i ∈ Ioo c (c + 1)) (hy' : ∀ i, y i ∈ Ioo c (c + 1)) :
    ∃ (g : circleDiffeoGroup) (f : ℝ → ℝ), ContDiff ℝ ∞ f ∧ StrictMono f ∧
      (∀ t, f (t + 1) = f t + 1) ∧
      (∀ t, g.val (circleTurnPoint t) = circleTurnPoint (f t)) ∧ f c = c ∧ ∀ i, f (x i) = y i := by
  induction n with
  | zero => exact ⟨1, id, contDiff_id, strictMono_id, fun _ ↦ rfl, fun _ ↦ rfl, rfl, finZeroElim⟩
  | succ n ih =>
    obtain ⟨g, f, hf, hm, hadd, hg, hc, hxy⟩ := ih (hx.comp Fin.strictMono_castSucc)
      (hy.comp Fin.strictMono_castSucc) (fun i ↦ hx' i.castSucc) (fun i ↦ hy' i.castSucc)
    simp only [Function.comp_apply] at hxy
    obtain ⟨l, hcl, hyl, hly, hlf⟩ : ∃ l, c ≤ l ∧ (∀ i : Fin n, y i.castSucc ≤ l) ∧
        l < y (Fin.last n) ∧ l < f (x (Fin.last n)) := by
      cases n with
      | zero => exact ⟨c, le_rfl, finZeroElim, (hy' _).1, hc.symm.trans_lt (hm (hx' _).1)⟩
      | succ n =>
        refine ⟨y (Fin.last n).castSucc, (hy' _).1.le,
          fun i ↦ hy.monotone (Fin.castSucc_le_castSucc_iff.2 i.le_last),
          hy (Fin.castSucc_lt_last _), ?_⟩
        rw [← hxy]
        exact hm (hx (Fin.castSucc_lt_last _))
    have hfc : f (x (Fin.last n)) < c + 1 := by
      simpa only [hadd, hc] using hm (hx' (Fin.last n)).2
    obtain ⟨h, φ, hφ, hφm, hφadd, hh, hφid, hφz⟩ :=
      exists_circleDiffeo_move hcl ⟨hlf, hfc⟩ ⟨hly, (hy' _).2⟩
    refine ⟨h * g, φ ∘ f, hφ.comp hf, hφm.comp hm, fun t ↦ ?_, fun t ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp only [Function.comp_apply, hadd, hφadd]
    · change h.val (g.val (circleTurnPoint t)) = circleTurnPoint (φ (f t))
      rw [hg, hh]
    · rw [Function.comp_apply, hc, hφid c ⟨le_rfl, hcl⟩]
    · refine Fin.lastCases hφz (fun i ↦ ?_) i
      rw [Function.comp_apply, hxy, hφid _ ⟨(hy' _).1.le, hyl i⟩]

private theorem circleTurnPoint_neg_half : circleTurnPoint (-(1 / 2)) = OnePoint.infty := by
  rw [← circleTurnPoint_half (-1)]
  norm_num

/-- Two bounded arcs with disjoint closures have their end points in order between two consecutive
turns that give infinity, up to the order of the two arcs. -/
private theorem exists_turns_of_disjoint {I₁ I₂ : ProperArc} (hI₁ : I₁.IsBounded)
    (hI₂ : I₂.IsBounded)
    (hI : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ r : Fin 4 → ℝ, StrictMono r ∧ (∀ i, r i ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 2) + 1)) ∧
      (((I₁ : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo (r 0) (r 1) ∧
          (I₂ : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo (r 2) (r 3)) ∨
        ((I₂ : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo (r 0) (r 1) ∧
          (I₁ : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo (r 2) (r 3))) := by
  rw [ProperArc.IsBounded, ← circleTurnPoint_neg_half] at hI₁ hI₂
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, h₁⟩ := I₁.turnArc_of_cut hI₁
  obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, h₂⟩ := I₂.turnArc_of_cut hI₂
  have hlist {a b a' b' : ℝ} (ha : -(1 / 2) < a) (hab : a < b) (hba' : b < a') (hab' : a' < b')
      (hb' : b' < -(1 / 2) + 1) : StrictMono ![a, b, a', b'] ∧
        ∀ i, ![a, b, a', b'] i ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
    refine ⟨Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> assumption
    · fin_cases i <;> constructor <;> simp <;> linarith
  have hsep : b₁ < a₂ ∨ b₂ < a₁ := by
    by_contra! h
    rw [h₁, h₂, closure_turnPoint_image_Ioo hab₁, closure_turnPoint_image_Ioo hab₂] at hI
    exact disjoint_left.1 hI
      (mem_image_of_mem _ ⟨le_max_left a₁ a₂, max_le hab₁.le h.1⟩)
      (mem_image_of_mem _ ⟨le_max_right a₁ a₂, max_le h.2 hab₂.le⟩)
  rcases hsep with h | h
  · obtain ⟨hm, hi⟩ := hlist ha₁ hab₁ h hab₂ hb₂
    exact ⟨_, hm, hi, .inl ⟨h₁, h₂⟩⟩
  · obtain ⟨hm, hi⟩ := hlist ha₂ hab₂ h hab₁ hb₁
    exact ⟨_, hm, hi, .inr ⟨h₂, h₁⟩⟩

/-- **Two pairs of bounded arcs.** A diffeomorphism that fixes the point at infinity takes a pair of
bounded arcs with disjoint closures to any other such pair, up to the order.
`module: four-point-diffeo.arcs` -/
theorem exists_circleDiffeo_map_boundedArcs {I₁ I₂ J₁ J₂ : ProperArc} (hI₁ : I₁.IsBounded)
    (hI₂ : I₂.IsBounded) (hJ₁ : J₁.IsBounded) (hJ₂ : J₂.IsBounded)
    (hI : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (hJ : Disjoint (closure (J₁ : Set (OnePoint ℝ))) (closure (J₂ : Set (OnePoint ℝ)))) :
    ∃ g : circleDiffeoGroup, g.val OnePoint.infty = OnePoint.infty ∧
      ((I₁.map g.val = J₁ ∧ I₂.map g.val = J₂) ∨ (I₁.map g.val = J₂ ∧ I₂.map g.val = J₁)) := by
  obtain ⟨r, hr, hr', hIr⟩ := exists_turns_of_disjoint hI₁ hI₂ hI
  obtain ⟨s, hs, hs', hJs⟩ := exists_turns_of_disjoint hJ₁ hJ₂ hJ
  obtain ⟨g, f, hf, hm, -, hg, hc, hrs⟩ := exists_circleDiffeo_interpolate hr hs hr' hs'
  have hmap {I J : ProperArc} {i j : Fin 4} (hij : i < j)
      (hI : (I : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo (r i) (r j))
      (hJ : (J : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo (s i) (s j)) : I.map g.val = J := by
    have hri : r j < r i + 1 := by linarith [(hr' i).1, (hr' j).2]
    have hsi : f (r j) < f (r i) + 1 := by
      rw [hrs, hrs]
      linarith [(hs' i).1, (hs' j).2]
    obtain rfl : I = .ofTurnIoo (r i) (r j) (hr hij) hri := ProperArc.ext hI
    rw [ProperArc.map_ofTurnIoo g.val hm hf.continuous hg _ _ hsi]
    apply ProperArc.ext
    rw [ProperArc.coe_ofTurnIoo, hrs, hrs, hJ]
  refine ⟨g, by rw [← circleTurnPoint_neg_half, hg, hc], ?_⟩
  have h₀ : (0 : Fin 4) < 1 := by decide
  have h₂ : (2 : Fin 4) < 3 := by decide
  rcases hIr with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hJs with ⟨k, k'⟩ | ⟨k, k'⟩
  · exact .inl ⟨hmap h₀ h k, hmap h₂ h' k'⟩
  · exact .inr ⟨hmap h₀ h k, hmap h₂ h' k'⟩
  · exact .inr ⟨hmap h₂ h' k', hmap h₀ h k⟩
  · exact .inl ⟨hmap h₂ h' k', hmap h₀ h k⟩

end CftAnyons
