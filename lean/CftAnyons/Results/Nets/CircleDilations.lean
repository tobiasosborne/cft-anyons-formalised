/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleDiffeo
import CftAnyons.ForMathlib.CircleLiftHomeomorph
import CftAnyons.ForMathlib.PeriodicDilation
import CftAnyons.ForMathlib.PeriodicHomeomorph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! # Dilations and arc extensions in the diffeomorphism group of the circle

One explicit family of lifts, `exists_contDiff_periodic_dilation`, gives the dilations of an arc
about one of its points and, at the parameter `1 / 96`, the two extensions of a shoulder arc to the
complement of the middle arc. -/

@[expose] public section

open Set
open scoped ContDiff

namespace CftAnyons

/-- A homeomorphism of the circle with an increasing lift maps a turn arc to the arc between the
lifted end points. `module: circle-dilations.map_turn_arc` -/
theorem ProperArc.map_ofTurnIoo (g : OnePoint ℝ ≃ₜ OnePoint ℝ) {f : ℝ → ℝ} (hf : StrictMono f)
    (hc : Continuous f) (hg : ∀ t, g (circleTurnPoint t) = circleTurnPoint (f t))
    {a b : ℝ} (hab : a < b) (hb : b < a + 1) (hfb : f b < f a + 1) :
    (ProperArc.ofTurnIoo a b hab hb).map g = ProperArc.ofTurnIoo (f a) (f b) (hf hab) hfb := by
  have him : f '' Ioo a b = Ioo (f a) (f b) := by
    refine Subset.antisymm ?_ (intermediate_value_Ioo hab.le hc.continuousOn)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hf ht.1, hf ht.2⟩
  apply ProperArc.ext
  rw [ProperArc.coe_map, ProperArc.coe_ofTurnIoo, ProperArc.coe_ofTurnIoo, ← him, image_image,
    image_image]
  simp only [hg]

/-- The complementary arc of a turn arc is the arc over the rest of the turn.
`module: circle-dilations.compl_turn_arc` -/
theorem ProperArc.compl_ofTurnIoo {a b : ℝ} (hab : a < b) (hb : b < a + 1) :
    (ProperArc.ofTurnIoo a b hab hb).compl =
      ProperArc.ofTurnIoo b (a + 1) hb (by linarith) := by
  apply ProperArc.ext
  rw [ProperArc.coe_compl, interior_compl, ProperArc.closure_ofTurnIoo, ProperArc.coe_ofTurnIoo]
  ext p
  constructor
  · intro hp
    obtain ⟨s, rfl⟩ := circleTurnPoint_surjective p
    obtain ⟨t, ht, hst⟩ := circleTurnPoint_periodic.exists_mem_Ico one_pos s a
    rw [hst] at hp ⊢
    exact ⟨t, ⟨not_le.1 fun h ↦ hp ⟨t, ⟨ht.1, h⟩, rfl⟩, ht.2⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
    have := circleTurnPoint_injOn_Ico a ⟨hs.1, hs.2.trans_lt hb⟩ ⟨hab.le.trans ht.1.le, ht.2⟩ hst
    exact absurd (this ▸ hs.2) (not_le.2 ht.1)

/-- A turn arc does not change when both ends move by one turn. -/
private theorem ofTurnIoo_add_one {a b : ℝ} (hab : a < b) (hb : b < a + 1) :
    ProperArc.ofTurnIoo (a + 1) (b + 1) (by linarith) (by linarith) =
      ProperArc.ofTurnIoo a b hab hb := by
  apply ProperArc.ext
  rw [ProperArc.coe_ofTurnIoo, ProperArc.coe_ofTurnIoo, ← image_add_const_Ioo, image_image]
  simp only [circleTurnPoint_periodic _]

/-- A smooth lift with positive derivative that is the identity on `[b', a' + 1]` belongs to a
circle diffeomorphism which moves only points over `[a', b']`. -/
private theorem exists_circleDiffeo_of_lift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hadd : ∀ t, f (t + 1) = f t + 1) (hpos : ∀ t, 0 < deriv f t) {a' b' : ℝ}
    (hid : ∀ t ∈ Icc b' (a' + 1), f t = t) :
    ∃ h : circleDiffeoGroup, (∀ t, h.val (circleTurnPoint t) = circleTurnPoint (f t)) ∧
      closure {p | h.val p ≠ p} ⊆ circleTurnPoint '' Icc a' b' := by
  obtain ⟨e, rfl, hm, hsymm, -⟩ := exists_homeomorph_of_deriv_pos_of_add_one hf hadd hpos
  obtain ⟨g, hg⟩ := Circle.exists_homeomorph_of_add_one e hadd
  let G : OnePoint ℝ ≃ₜ OnePoint ℝ := (netCayley.trans g).trans netCayley.symm
  have hG (t : ℝ) : G (circleTurnPoint t) = circleTurnPoint (e t) := by
    change netCayley.symm (g (netCayley (netCayley.symm _))) = netCayley.symm _
    rw [netCayley.apply_symm_apply, hg]
  refine ⟨⟨G, e, hm, hf, hsymm, hadd, hG⟩, hG, ?_⟩
  have hset : {p | G p ≠ p} = netCayley ⁻¹' {z | g z ≠ z} := by
    ext p
    exact not_congr netCayley.symm_apply_eq
  change closure {p | G p ≠ p} ⊆ _
  rw [hset, ← netCayley.preimage_closure]
  intro p hp
  obtain ⟨t, ht, htp⟩ := Circle.closure_ne_subset_image_Icc hg hid hp
  exact ⟨t, ht, netCayley.symm_apply_eq.2 htp⟩

/-- The dilations of `exists_circleDiffeo_dilation`, with the periodicity of the lifts. -/
private theorem exists_dilation_add_one {a u c v b : ℝ} (hau : a < u) (huc : u ≤ c) (hcv : c ≤ v)
    (hvb : v < b) (hba : b ≤ a + 1) :
    ∃ (F : ℝ → ℝ → ℝ) (h : Ioc (0 : ℝ) 1 → circleDiffeoGroup),
      (∀ s t, F s (t + 1) = F s t + 1) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) ∧
      (∀ (s : Ioc (0 : ℝ) 1) (t : ℝ), (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) ∧
      (∀ s : Ioc (0 : ℝ) 1, StrictMono (F s)) ∧
      (∀ s, ∀ t ∈ Icc u v, F s t = c + s * (t - c)) ∧
      (∀ s, ∀ t ∈ Icc b (a + 1), F s t = t) ∧
      (∀ s : Ioc (0 : ℝ) 1, s.val = 1 → h s = 1) ∧
      ∀ s : Ioc (0 : ℝ) 1, closure {p | (h s).val p ≠ p} ⊆ circleTurnPoint '' Ioo a b := by
  obtain ⟨F, hF, hadd, hone, hdil, ⟨a', b', ha', -, -, hb', hid⟩, hpos⟩ :=
    exists_contDiff_periodic_dilation hau huc hcv hvb hba
  have hex (s : Ioc (0 : ℝ) 1) := exists_circleDiffeo_of_lift (f := F s)
    (hF.comp (contDiff_const.prodMk contDiff_id)) (hadd s) (hpos s s.2.1 s.2.2) (hid s)
  choose h hh hsupp using hex
  refine ⟨F, h, hadd, hF, hh, fun s ↦ strictMono_of_deriv_pos (hpos s s.2.1 s.2.2), hdil,
    fun s t ht ↦ hid s t ⟨hb'.le.trans ht.1, by linarith [ht.2]⟩, fun s hs ↦ ?_, fun s ↦
      (hsupp s).trans (image_mono (Icc_subset_Ioo ha' hb'))⟩
  apply Subtype.ext
  ext1 p
  obtain ⟨t, rfl⟩ := circleTurnPoint_surjective p
  rw [hh, hs, hone]
  rfl

/-- **Dilations of an arc.** For `a < u ≤ c ≤ v < b ≤ a + 1` there is a smooth family of circle
diffeomorphisms whose lifts multiply the distance from `c` by `s` on `[u, v]` and which move only
points over a compact part of `(a, b)`. `module: circle-dilations.dilation` -/
theorem exists_circleDiffeo_dilation {a u c v b : ℝ} (hau : a < u) (huc : u ≤ c) (hcv : c ≤ v)
    (hvb : v < b) (hba : b ≤ a + 1) :
    ∃ (F : ℝ → ℝ → ℝ) (h : Ioc (0 : ℝ) 1 → circleDiffeoGroup),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ F p.1 p.2) ∧
      (∀ (s : Ioc (0 : ℝ) 1) (t : ℝ), (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) ∧
      (∀ s : Ioc (0 : ℝ) 1, StrictMono (F s)) ∧
      (∀ s, ∀ t ∈ Icc u v, F s t = c + s * (t - c)) ∧
      (∀ s, ∀ t ∈ Icc b (a + 1), F s t = t) ∧
      (∀ s : Ioc (0 : ℝ) 1, s.val = 1 → h s = 1) ∧
      ∀ s : Ioc (0 : ℝ) 1, closure {p | (h s).val p ≠ p} ⊆ circleTurnPoint '' Ioo a b := by
  obtain ⟨F, h, -, H⟩ := exists_dilation_add_one hau huc hcv hvb hba
  exact ⟨F, h, H⟩

/-- A diffeomorphism supported in the arc `(-1/128, 7/8)` that extends the left shoulder
`(-1/4, -1/128)` to the complement of the middle arc.
`module: circle-dilations.left_extension` -/
theorem exists_circleDiffeo_left_extension :
    ∃ g : circleDiffeoGroup,
      (ProperArc.ofTurnIoo (-(1 / 4)) (-(1 / 128)) (by norm_num) (by norm_num)).map g.val =
        (ProperArc.ofTurnIoo (-(1 / 128)) (1 / 128) (by norm_num) (by norm_num)).compl ∧
      closure {p | g.val p ≠ p} ⊆
        (ProperArc.ofTurnIoo (-(1 / 128)) (7 / 8) (by norm_num) (by norm_num) :
          Set (OnePoint ℝ)) := by
  obtain ⟨F, h, -, hF, hh, hm, hdil, hid, -, hsupp⟩ := exists_dilation_add_one
    (a := -(1 / 128)) (u := -(1 / 256)) (c := 0) (v := 3 / 4) (b := 7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let s : Ioc (0 : ℝ) 1 := ⟨1 / 96, by norm_num, by norm_num⟩
  have hc : Continuous (F s) := (hF.comp (contDiff_const.prodMk contDiff_id)).continuous
  have h₁ : F s (-(1 / 4) + 1) = 1 / 128 := by
    rw [hdil _ _ ⟨by norm_num, by norm_num⟩]; norm_num [s]
  have h₂ : F s (-(1 / 128) + 1) = -(1 / 128) + 1 := hid _ _ ⟨by norm_num, by norm_num⟩
  refine ⟨h s, ?_, hsupp s⟩
  rw [ProperArc.compl_ofTurnIoo, ← ofTurnIoo_add_one,
    ProperArc.map_ofTurnIoo _ (hm s) hc (hh s) _ _ (by rw [h₁, h₂]; norm_num)]
  simp only [h₁, h₂]

/-- A diffeomorphism supported in the arc `(-7/8, 1/128)` that extends the right shoulder
`(1/128, 1/4)` to the complement of the middle arc.
`module: circle-dilations.right_extension` -/
theorem exists_circleDiffeo_right_extension :
    ∃ g : circleDiffeoGroup,
      (ProperArc.ofTurnIoo (1 / 128) (1 / 4) (by norm_num) (by norm_num)).map g.val =
        (ProperArc.ofTurnIoo (-(1 / 128)) (1 / 128) (by norm_num) (by norm_num)).compl ∧
      closure {p | g.val p ≠ p} ⊆
        (ProperArc.ofTurnIoo (-(7 / 8)) (1 / 128) (by norm_num) (by norm_num) :
          Set (OnePoint ℝ)) := by
  obtain ⟨F, h, hadd, hF, hh, hm, hdil, hid, -, hsupp⟩ := exists_dilation_add_one
    (a := -(7 / 8)) (u := -(3 / 4)) (c := 0) (v := 1 / 256) (b := 1 / 128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let s : Ioc (0 : ℝ) 1 := ⟨1 / 96, by norm_num, by norm_num⟩
  have hc : Continuous (F s) := (hF.comp (contDiff_const.prodMk contDiff_id)).continuous
  have h₁ : F s (1 / 128) = 1 / 128 := hid _ _ ⟨by norm_num, by norm_num⟩
  have h₂ : F s (1 / 4) = -(1 / 128) + 1 := by
    rw [show (1 / 4 : ℝ) = -(3 / 4) + 1 by norm_num, hadd, hdil _ _ ⟨by norm_num, by norm_num⟩]
    norm_num [s]
  refine ⟨h s, ?_, hsupp s⟩
  rw [ProperArc.compl_ofTurnIoo,
    ProperArc.map_ofTurnIoo _ (hm s) hc (hh s) _ _ (by rw [h₁, h₂]; norm_num)]
  simp only [h₁, h₂]

end CftAnyons
