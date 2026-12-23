/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Defs.ShortArc
import CftAnyons.ForMathlib.TensorSlices
import CftAnyons.Results.Nets.ArcAlgebraFactor
import CftAnyons.Results.Nets.ExpectationBasis
import CftAnyons.Results.Nets.FiniteIndexRelativeCommutant
import CftAnyons.Results.Nets.IntertwinerSpaceFinite
import CftAnyons.Results.Nets.MobiusNetHaagDuality
import CftAnyons.Results.Nets.PointChargeTrivial
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.SplitArcAlgebras
import CftAnyons.Results.Nets.TwoArcGapIndex
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! # Strong additivity from finite two-interval index

Let the point `p` cut the arc `I.compl` into `J₁` and `J₂`, and let `M` be the algebra of the
operators that commute with the algebras of `J₁` and `J₂`. It contains the algebra `N` of `I`, and
strong additivity is `M = N`.

* The operators of `M` that commute with `N` form a finite-dimensional space, because the index of
  two arcs is finite. By `module: point-charge-trivial` they are scalars.
* The expectation for the pair of `I` and a small arc around `p` maps `M` onto `N`.
* It has a one-element basis `m`. The operators `t` of `M` that intertwine in the same way as `m`
  form a finite-dimensional space. By `module: point-charge-trivial` it lies in `N`, and so does
  `M`.
-/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor

/-! ### Arcs next to a cut -/

namespace ProperArc

variable {I J₁ J₂ : ProperArc} {p : OnePoint ℝ}

/-- The closure of an arc is the complement of the complementary arc. -/
private theorem closure_eq_compl (I : ProperArc) :
    closure (I : Set (OnePoint ℝ)) = (I.compl : Set (OnePoint ℝ))ᶜ := by
  rw [coe_compl, interior_compl, _root_.compl_compl]

/-- Turn coordinates for an arc that is cut at a point into two arcs, up to the order of the two. -/
private theorem exists_turns_of_cut {J : ProperArc} (hp : p ∈ J)
    (hJ : (J : Set (OnePoint ℝ)) \ {p} = (J₁ : Set (OnePoint ℝ)) ∪ J₂) :
    ∃ (a t b : ℝ) (hat : a < t) (htb : t < b) (hb : b < a + 1),
      J = ofTurnIoo a b (hat.trans htb) hb ∧ p = circleTurnPoint t ∧
      ((J₁ = ofTurnIoo a t hat (htb.trans hb) ∧ J₂ = ofTurnIoo t b htb (by linarith)) ∨
        (J₁ = ofTurnIoo t b htb (by linarith) ∧ J₂ = ofTurnIoo a t hat (htb.trans hb))) := by
  obtain ⟨q, hq⟩ := J.property.2.2
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective q
  rw [interior_compl] at hq
  obtain ⟨a, b, hca, hab, hbc, hJ'⟩ := J.turnArc_of_cut hq
  have hb : b < a + 1 := by linarith
  obtain rfl : J = .ofTurnIoo a b hab hb := ProperArc.ext (by rw [hJ', coe_ofTurnIoo])
  rw [← SetLike.mem_coe, coe_ofTurnIoo] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  refine ⟨a, t, b, ht.1, ht.2, hb, rfl, rfl, ?_⟩
  rw [ofTurnIoo_sdiff_singleton hab hb ht.1 ht.2] at hJ
  set L := ofTurnIoo a t ht.1 (ht.2.trans hb)
  set R := ofTurnIoo t b ht.2 (hb.trans (by linarith [ht.1]))
  have hd : Disjoint (L : Set (OnePoint ℝ)) R := disjoint_ofTurnIoo _ _ _ _ le_rfl (by linarith)
  have hside {K : ProperArc} (hK : (K : Set (OnePoint ℝ)) ⊆ (L : Set (OnePoint ℝ)) ∪ R) :=
    K.isConnected.isPreconnected.subset_or_subset L.isOpen R.isOpen hd hK
  have key {K K' : ProperArc} (h : (L : Set (OnePoint ℝ)) ∪ R = (K : Set (OnePoint ℝ)) ∪ K')
      (hK : (K : Set (OnePoint ℝ)) ⊆ L) (hK' : (K' : Set (OnePoint ℝ)) ⊆ R) : K = L ∧ K' = R := by
    refine ⟨ProperArc.ext (hK.antisymm fun x hx ↦ ?_), ProperArc.ext (hK'.antisymm fun x hx ↦ ?_)⟩
    · exact (h.subset (.inl hx)).resolve_right fun hx' ↦ disjoint_left.mp hd hx (hK' hx')
    · exact (h.subset (.inr hx)).resolve_left fun hx' ↦ disjoint_left.mp hd (hK hx') hx
  rcases hside (subset_union_left.trans hJ.symm.subset) with h₁ | h₁ <;>
    rcases hside (subset_union_right.trans hJ.symm.subset) with h₂ | h₂
  · obtain ⟨x, hx⟩ := R.isConnected.nonempty
    exact absurd hx (disjoint_left.mp hd (union_subset h₁ h₂ (hJ.subset (.inr hx))))
  · exact .inl (key hJ h₁ h₂)
  · exact .inr (key (hJ.trans (union_comm _ _)) h₂ h₁).symm
  · obtain ⟨x, hx⟩ := L.isConnected.nonempty
    exact absurd (union_subset h₁ h₂ (hJ.subset (.inl hx))) (disjoint_left.mp hd hx)

/-- Removing a closed interval of turns from an arc leaves two arcs. -/
private theorem compl_closure_union {a s t b : ℝ} (has : a < s) (hst : s < t) (htb : t < b)
    (hb : b < a + 1) (hI : I.compl = ofTurnIoo a b (by linarith) hb) :
    Disjoint (closure (I : Set (OnePoint ℝ)))
        (closure (ofTurnIoo s t hst (by linarith) : Set (OnePoint ℝ))) ∧
      (ofTurnIoo a s has (by linarith) ∪ ofTurnIoo t b htb (by linarith) : Set (OnePoint ℝ)) =
        (closure (I : Set (OnePoint ℝ)) ∪
          closure (ofTurnIoo s t hst (by linarith) : Set (OnePoint ℝ)))ᶜ := by
  have hinj : InjOn circleTurnPoint (Ioo a b) := (circleTurnPoint_injOn_Ico a).mono
    (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right hb.le))
  have hsub : Icc s t ⊆ Ioo a b := Icc_subset_Ioo has htb
  rw [closure_eq_compl, hI, closure_ofTurnIoo, compl_union, _root_.compl_compl]
  simp only [coe_ofTurnIoo]
  refine ⟨disjoint_compl_left.mono_right (image_mono hsub), ?_⟩
  rw [← sdiff_eq, ← hinj.image_sdiff_subset hsub, ← image_union]
  congr 1
  ext x
  simp only [Set.mem_sdiff, mem_Ioo, mem_Icc, mem_union]
  grind

/-- Next to a cut there is an arc `V` in `J₂` whose gaps to `I` are `J₁` and an arc in `J₂`. -/
private theorem exists_gap_of_cut (hp : p ∈ I.compl)
    (hJ : (I.compl : Set (OnePoint ℝ)) \ {p} = (J₁ : Set (OnePoint ℝ)) ∪ J₂) :
    ∃ V K : ProperArc, V ≤ J₂ ∧ K ≤ J₂ ∧
      Disjoint (closure (I : Set (OnePoint ℝ))) (closure (V : Set (OnePoint ℝ))) ∧
      (J₁ ∪ K : Set (OnePoint ℝ)) =
        (closure (I : Set (OnePoint ℝ)) ∪ closure (V : Set (OnePoint ℝ)))ᶜ := by
  obtain ⟨a, t, b, hat, htb, hb, hI, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_turns_of_cut hp hJ
  · have h := compl_closure_union hat (show t < (t + b) / 2 by linarith)
      (show (t + b) / 2 < b by linarith) hb hI
    exact ⟨_, _, image_mono (Ioo_subset_Ioo_right (by linarith)),
      image_mono (Ioo_subset_Ioo_left (by linarith)), h.1, h.2⟩
  · have h := compl_closure_union (show a < (a + t) / 2 by linarith)
      (show (a + t) / 2 < t by linarith) htb hb hI
    exact ⟨_, _, image_mono (Ioo_subset_Ioo_left (by linarith)),
      image_mono (Ioo_subset_Ioo_right (by linarith)), h.1, (union_comm _ _).trans h.2⟩

/-- Around a cut there is an arc `Q` whose gaps to `I` lie in `J₁` and `J₂`. -/
private theorem exists_arc_around_cut (hp : p ∈ I.compl)
    (hJ : (I.compl : Set (OnePoint ℝ)) \ {p} = (J₁ : Set (OnePoint ℝ)) ∪ J₂) :
    ∃ Q Q₁ Q₂ K₁ K₂ : ProperArc, p ∈ Q ∧
      (Q : Set (OnePoint ℝ)) \ {p} = (Q₁ : Set (OnePoint ℝ)) ∪ Q₂ ∧ Q₁ ≤ J₁ ∧ Q₂ ≤ J₂ ∧
      K₁ ≤ J₁ ∧ K₂ ≤ J₂ ∧
      Disjoint (closure (I : Set (OnePoint ℝ))) (closure (Q : Set (OnePoint ℝ))) ∧
      (K₁ ∪ K₂ : Set (OnePoint ℝ)) =
        (closure (I : Set (OnePoint ℝ)) ∪ closure (Q : Set (OnePoint ℝ)))ᶜ := by
  obtain ⟨a, t, b, hat, htb, hb, hI, rfl, hJ'⟩ := exists_turns_of_cut hp hJ
  have h₁ : a < (a + t) / 2 := by linarith
  have h₂ : (a + t) / 2 < t := by linarith
  have h₃ : t < (t + b) / 2 := by linarith
  have h₄ : (t + b) / 2 < b := by linarith
  have h := compl_closure_union h₁ (h₂.trans h₃) h₄ hb hI
  have hQ := ofTurnIoo_sdiff_singleton (h₂.trans h₃) (by linarith) h₂ h₃
  have hpQ : circleTurnPoint t ∈ ofTurnIoo ((a + t) / 2) ((t + b) / 2) (h₂.trans h₃)
      (by linarith) := ⟨t, ⟨h₂, h₃⟩, rfl⟩
  rcases hJ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, _, _, _, hpQ, hQ, image_mono (Ioo_subset_Ioo_left h₁.le),
      image_mono (Ioo_subset_Ioo_right h₄.le), image_mono (Ioo_subset_Ioo_right h₂.le),
      image_mono (Ioo_subset_Ioo_left h₃.le), h.1, h.2⟩
  · exact ⟨_, _, _, _, _, hpQ, hQ.trans (union_comm _ _), image_mono (Ioo_subset_Ioo_right h₄.le),
      image_mono (Ioo_subset_Ioo_left h₁.le), image_mono (Ioo_subset_Ioo_left h₃.le),
      image_mono (Ioo_subset_Ioo_right h₂.le), h.1, (union_comm _ _).trans h.2⟩

end ProperArc

/-! ### The three steps -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Only scalars commute with a factor and its commutant. -/
private theorem exists_eq_smul_one_of_commute {A : LocalMobiusNet H} (hv : A.HasUniqueVacuum)
    (I : ProperArc) (T : H →L[ℂ] H)
    (hT : ∀ s ∈ (A.algebras I : Set (H →L[ℂ] H)) ∪ (A.algebras I).commutant, Commute s T) :
    ∃ z : ℂ, T = z • 1 := by
  refine hv.exists_eq_smul_one I ?_ ?_
  · rw [← (A.algebras I).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    exact fun s hs ↦ (hT s (.inr hs)).eq
  · rw [VonNeumannAlgebra.mem_commutant_iff]
    exact fun s hs ↦ (hT s (.inl hs)).eq

section TwoArcs

variable {A : LocalMobiusNet H} {I V : ProperArc} {W : H ≃ₗᵢ[ℂ] H ⊗̂ H}

/-- The algebra of two arcs with disjoint closures is a factor. -/
private theorem twoArcAlgebra_factor (hv : A.HasUniqueVacuum)
    (hW : ∀ a ∈ A.toCircleNet.algebras I, ∀ b ∈ A.toCircleNet.algebras V,
      W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b) {z : H →L[ℂ] H}
    (hz : z ∈ A.toCircleNet.twoArcAlgebra I V)
    (hz' : z ∈ (A.toCircleNet.twoArcAlgebra I V).commutant) : ∃ c : ℂ, z = c • 1 := by
  rw [CircleNet.mem_commutant_twoArcAlgebra] at hz'
  have hz₀ := hz
  rw [← SetLike.mem_coe, CircleNet.coe_twoArcAlgebra] at hz₀
  obtain ⟨b, hb⟩ := HilbertTensor.exists_eq_map_one_left_of_scalar
    (exists_eq_smul_one_of_commute hv I) (X := W.conjStarAlgEquiv z) fun s hs ↦ by
      rcases hs with hs | hs
      · rw [← conjStarAlgEquiv_eq_map_left hW hs]
        exact (hz'.1 s hs).map W.conjStarAlgEquiv
      · exact commute_map_left_of_mem hW
          (fun a ha ↦ VonNeumannAlgebra.mem_commutant_iff.mp hs a ha) hz₀
  obtain ⟨a, ha⟩ := HilbertTensor.exists_eq_map_one_right_of_scalar
    (exists_eq_smul_one_of_commute hv V) (X := W.conjStarAlgEquiv z) fun s hs ↦ by
      rcases hs with hs | hs
      · rw [← conjStarAlgEquiv_eq_map_right hW hs]
        exact (hz'.2 s hs).map W.conjStarAlgEquiv
      · exact commute_map_right_of_mem hW
          (fun a ha ↦ VonNeumannAlgebra.mem_commutant_iff.mp hs a ha) hz₀
  obtain ⟨c, hc⟩ := HilbertTensor.exists_eq_smul_one_of_map_eq (ha.symm.trans hb)
  refine ⟨c, EquivLike.injective W.conjStarAlgEquiv ?_⟩
  rw [ha, hc, map_smul, map_one]

end TwoArcs

section Cut

variable {A : LocalMobiusNet H} {I J₁ J₂ : ProperArc} {p : OnePoint ℝ}

/-- A unitary that preserves the algebras of two arcs preserves the commutant. -/
private theorem conj_mem_commutant {u : unitary (H →L[ℂ] H)}
    (hu : ∀ K ∈ ({J₁, J₂} : Set ProperArc),
      (fun x : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) ''
        (A.algebras K : Set (H →L[ℂ] H)) = A.algebras K)
    {x : H →L[ℂ] H} (hx : x ∈ (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant) :
    (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H) ∈
      (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant := by
  rw [CircleNet.mem_commutant_twoArcAlgebra] at hx ⊢
  have h {K : ProperArc} (hK : K ∈ ({J₁, J₂} : Set ProperArc))
      (hx : ∀ a ∈ A.toCircleNet.algebras K, Commute a x) (a : H →L[ℂ] H)
      (ha : a ∈ A.toCircleNet.algebras K) :
      Commute a ((u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) := by
    obtain ⟨b, hb, rfl⟩ := (hu K hK).symm.subset ha
    exact (hx b hb).map (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u)
  exact ⟨h (.inl rfl) hx.1, h (.inr rfl) hx.2⟩

/-- An arc in the complement of `I` is disjoint from `I`. -/
private theorem algebras_le_commutant
    (hJ : (I.compl : Set (OnePoint ℝ)) \ {p} = (J₁ : Set (OnePoint ℝ)) ∪ J₂) :
    A.algebras I ≤ (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant := fun a ha ↦ by
  have hd : Disjoint (J₁ ∪ J₂ : Set (OnePoint ℝ)) I :=
    hJ ▸ I.disjoint_compl.symm.mono_left sdiff_subset
  rw [disjoint_union_left] at hd
  rw [CircleNet.mem_commutant_twoArcAlgebra]
  exact ⟨fun b hb ↦ A.locality hd.1 b hb a ha, fun b hb ↦ A.locality hd.2 b hb a ha⟩

/-- **Step 1.** Only scalars commute with the algebra of `I` and with those of the two parts of its
complement without the point `p`. -/
private theorem exists_eq_smul_one_of_cut (hA : A.IsDiffeomorphismCovariant)
    (hv : A.HasUniqueVacuum) (hs : A.toCircleNet.HasSpatialSplit)
    (hi : A.toCircleNet.HasFiniteIndexPair) (hp : p ∈ I.compl)
    (hJ : (I.compl : Set (OnePoint ℝ)) \ {p} = (J₁ : Set (OnePoint ℝ)) ∪ J₂) {x : H →L[ℂ] H}
    (hx : x ∈ (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant)
    (hx' : x ∈ (A.algebras I).commutant) : ∃ z : ℂ, x = z • 1 := by
  obtain ⟨V, K, hV, hK, hd, hgap⟩ := ProperArc.exists_gap_of_cut hp hJ
  obtain ⟨E, hE, c, hc, hb⟩ := hA.hasFiniteIndex_gaps hi hd hgap
  obtain ⟨W, hW⟩ := hs I V hd
  let T : Submodule ℂ (H →L[ℂ] H) :=
    ((A.toCircleNet.twoArcAlgebra J₁ J₂).commutant.toStarSubalgebra ⊓
      (A.algebras I).commutant.toStarSubalgebra).toSubalgebra.toSubmodule
  have hT {y : H →L[ℂ] H} : y ∈ T ↔
      y ∈ (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant ∧ y ∈ (A.algebras I).commutant := Iff.rfl
  have : FiniteDimensional ℂ T := hE.finiteDimensional_of_commute hc hb
    (fun z hz hz' ↦ twoArcAlgebra_factor hv hW hz hz') T fun y hy ↦ by
      obtain ⟨hy, hy'⟩ := hT.mp hy
      rw [CircleNet.mem_commutant_twoArcAlgebra] at hy
      rw [CircleNet.mem_commutant_twoArcAlgebra, CircleNet.mem_commutant_twoArcAlgebra]
      exact ⟨⟨hy.1, fun a ha ↦ hy.2 a (A.algebras.monotone hK ha)⟩,
        fun a ha ↦ VonNeumannAlgebra.mem_commutant_iff.mp hy' a ha,
        fun a ha ↦ hy.2 a (A.algebras.monotone hV ha)⟩
  refine hv.exists_eq_smul_one I (A.mem_algebras_of_finiteDimensional hA hs hi hp hJ T
    (fun y hy ↦ ?_) (fun u hu hK y hy ↦ ?_) (hT.mpr ⟨hx, hx'⟩)) hx'
  · have := CircleNet.mem_commutant_twoArcAlgebra.mp (hT.mp hy).1
    exact ⟨VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha ↦ (this.1 a ha).eq,
      VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha ↦ (this.2 a ha).eq⟩
  · exact hT.mpr ⟨conj_mem_commutant hK (hT.mp hy).1,
      mul_mem (mul_mem hu (hT.mp hy).2) (star_mem hu)⟩

/-- **Step 2.** The expectation for `I` and a small arc around `p` maps onto the algebra of `I`. -/
private theorem hasFiniteIndex_of_cut (hA : A.IsDiffeomorphismCovariant)
    (hv : A.HasUniqueVacuum) (hs : A.toCircleNet.HasSpatialSplit)
    (hi : A.toCircleNet.HasFiniteIndexPair) (hp : p ∈ I.compl)
    (hJ : (I.compl : Set (OnePoint ℝ)) \ {p} = (J₁ : Set (OnePoint ℝ)) ∪ J₂) :
    HasFiniteIndex (A.algebras I) (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant := by
  obtain ⟨Q, Q₁, Q₂, K₁, K₂, hpQ, hQ, hQJ₁, hQJ₂, hK₁, hK₂, hd, hgap⟩ :=
    ProperArc.exists_arc_around_cut hp hJ
  obtain ⟨E, hE, c, hc, hb⟩ := hA.hasFiniteIndex_gaps hi hd hgap
  obtain ⟨W, hW⟩ := hs I Q hd
  have hQ₁ : Q₁ ≤ Q := (subset_union_left.trans hQ.symm.subset).trans sdiff_subset
  have hQ₂ : Q₂ ≤ Q := (subset_union_right.trans hQ.symm.subset).trans sdiff_subset
  have hM : (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant ≤
      (A.toCircleNet.twoArcAlgebra K₁ K₂).commutant := fun x hx ↦ by
    rw [CircleNet.mem_commutant_twoArcAlgebra] at hx ⊢
    exact ⟨fun a ha ↦ hx.1 a (A.algebras.monotone hK₁ ha),
      fun a ha ↦ hx.2 a (A.algebras.monotone hK₂ ha)⟩
  have hN : A.algebras I ≤ A.toCircleNet.twoArcAlgebra I Q :=
    A.toCircleNet.left_le_twoArcAlgebra I Q
  -- the values of `E` commute with the algebras of the two parts of `Q`
  have hcomm {x : H →L[ℂ] H} (hx : x ∈ (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant)
      {b : H →L[ℂ] H} (hbQ : b ∈ A.algebras Q) (hbx : Commute b x) : Commute b (E x) := by
    have hbP := A.toCircleNet.right_le_twoArcAlgebra I Q hbQ
    have h₁ := hE.bimodule b hbP x (hM hx) 1 (one_mem _)
    have h₂ := hE.bimodule 1 (one_mem _) x (hM hx) b hbP
    rw [mul_one, mul_one] at h₁
    rw [one_mul, one_mul] at h₂
    exact h₁.symm.trans ((congrArg E hbx.eq).trans h₂)
  have hmem (x : H →L[ℂ] H) (hx : x ∈ (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant) :
      E x ∈ A.algebras I := by
    have hx' := CircleNet.mem_commutant_twoArcAlgebra.mp hx
    have hy : E x ∈ A.toCircleNet.twoArcAlgebra I Q := hE.mem x (hM hx)
    have hy₀ := hy
    rw [← SetLike.mem_coe, CircleNet.coe_twoArcAlgebra] at hy₀
    obtain ⟨a, ha⟩ := HilbertTensor.exists_eq_map_one_right_of_scalar
      (S := (A.algebras Q₁ ∪ A.algebras Q₂ : Set (H →L[ℂ] H)) ∪ A.algebras Q.compl)
      (X := W.conjStarAlgEquiv (E x))
      (fun T hT ↦ exists_eq_smul_one_of_cut hA hv hs hi (I := Q.compl) (p := p)
        (by rwa [ProperArc.compl_compl]) (by rwa [ProperArc.compl_compl])
        (CircleNet.mem_commutant_twoArcAlgebra.mpr
          ⟨fun a ha ↦ hT a (.inl (.inl ha)), fun a ha ↦ hT a (.inl (.inr ha))⟩)
        (VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha ↦ (hT a (.inr ha)).eq))
      (by
        rintro s ((hs | hs) | hs)
        · rw [← conjStarAlgEquiv_eq_map_right hW (A.algebras.monotone hQ₁ hs)]
          exact (hcomm hx (A.algebras.monotone hQ₁ hs)
            (hx'.1 s (A.algebras.monotone hQJ₁ hs))).map W.conjStarAlgEquiv
        · rw [← conjStarAlgEquiv_eq_map_right hW (A.algebras.monotone hQ₂ hs)]
          exact (hcomm hx (A.algebras.monotone hQ₂ hs)
            (hx'.2 s (A.algebras.monotone hQJ₂ hs))).map W.conjStarAlgEquiv
        · exact commute_map_right_of_mem hW (fun b hb ↦ A.locality Q.disjoint_compl b hb s hs) hy₀)
    have haI : a ∈ A.algebras I := by
      rw [← (A.algebras I).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
      intro c hc
      have h := commute_map_left_of_mem hW
        (fun b hb ↦ VonNeumannAlgebra.mem_commutant_iff.mp hc b hb) hy₀
      rw [ha, Commute, SemiconjBy, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map] at h
      refine ContinuousLinearMap.ext fun ξ ↦ ?_
      have h₁ := congr($h (HilbertTensor.tmul ξ A.vacuum))
      rw [HilbertTensor.map_tmul, HilbertTensor.map_tmul, ← sub_eq_zero,
        ← sub_apply, ← map_sub, ← norm_eq_zero, HilbertTensor.norm_tmul] at h₁
      simpa [A.vacuum_norm, sub_eq_zero] using h₁
    have hay : E x = a := EquivLike.injective W.conjStarAlgEquiv (by
      rw [ha, conjStarAlgEquiv_eq_map_left hW haI])
    exact hay ▸ haI
  exact ⟨E,
    { le := algebras_le_commutant hJ
      mem := hmem
      map_add := fun x hx y hy ↦ hE.map_add x (hM hx) y (hM hy)
      map_smul := fun z x hx ↦ hE.map_smul z x (hM hx)
      map_star := fun x hx ↦ hE.map_star x (hM hx)
      nonneg := fun x hx ↦ hE.nonneg x (hM hx)
      of_mem := fun b hb ↦ hE.of_mem b (hN hb)
      bimodule := fun b hb x hx d hd ↦ hE.bimodule b (hN hb) x (hM hx) d (hN hd)
      normal := fun r ↦ (hE.normal r).mono fun _ hX ↦ ⟨hM hX.1, hX.2⟩ },
    c, hc, fun x hx ↦ hb x (hM hx)⟩

/-- The split property follows from its spatial form, by Haag duality. -/
private theorem hasSplitProperty_of_spatial (hs : A.toCircleNet.HasSpatialSplit) :
    A.toCircleNet.HasSplitProperty := by
  intro J I hJI
  have hd : Disjoint (closure (J : Set (OnePoint ℝ))) (closure (I.compl : Set (OnePoint ℝ))) := by
    rw [ProperArc.closure_eq_compl I.compl, ProperArc.compl_compl]
    exact disjoint_compl_right.mono_left hJI
  obtain ⟨W, hW⟩ := hs J I.compl hd
  -- the operators of the first factor
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := StarSubalgebra.centralizer ℂ
    (W.conjStarAlgEquiv.symm '' range (HilbertTensor.map 1))
  have hS {T : H →L[ℂ] H} :
      T ∈ S ↔ ∃ c : H →L[ℂ] H, W.conjStarAlgEquiv T = HilbertTensor.map c 1 := by
    have hset : T ∈ S ↔ ∀ d : H →L[ℂ] H,
        Commute (HilbertTensor.map 1 d) (W.conjStarAlgEquiv T) := by
      rw [← SetLike.mem_coe, StarSubalgebra.coe_centralizer]
      constructor
      · intro h d
        have := h (W.conjStarAlgEquiv.symm (HilbertTensor.map 1 d))
          (.inl (mem_image_of_mem _ (mem_range_self d)))
        simpa only [StarAlgEquiv.apply_symm_apply] using
          (show Commute _ T from this).map W.conjStarAlgEquiv
      · rintro h s (⟨_, ⟨d, rfl⟩, rfl⟩ | hs)
        · refine (Commute.of_map (f := W.conjStarAlgEquiv) (EquivLike.injective _) ?_).eq
          simpa only [StarAlgEquiv.apply_symm_apply] using h d
        · obtain ⟨_, ⟨d, rfl⟩, hd⟩ := hs
          refine (Commute.of_map (f := W.conjStarAlgEquiv) (EquivLike.injective _) ?_).eq
          have hs' : W.conjStarAlgEquiv s = HilbertTensor.map 1 (star d) := by
            rw [← star_star s, ← hd, map_star, StarAlgEquiv.apply_symm_apply,
              HilbertTensor.star_map, star_one]
          exact hs' ▸ h (star d)
    rw [hset]
    refine ⟨HilbertTensor.exists_eq_map_one_right, ?_⟩
    rintro ⟨c, hc⟩ d
    rw [hc, Commute, SemiconjBy, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, mul_one,
      one_mul, mul_one, one_mul]
  let F : VonNeumannAlgebra H :=
    { toStarSubalgebra := S
      centralizer_centralizer' := by
        simp [S, StarSubalgebra.coe_centralizer, centralizer_centralizer_centralizer] }
  refine ⟨F, ⟨H, H, _, _, inferInstance, _, _, inferInstance, W, fun T ↦ hS⟩,
    fun a ha ↦ hS.mpr ⟨a, conjStarAlgEquiv_eq_map_left hW ha⟩, fun T hT ↦ ?_⟩
  obtain ⟨c, hc⟩ := hS.mp hT
  have h := A.isHaagDual I.compl
  rw [ProperArc.compl_compl] at h
  rw [h, VonNeumannAlgebra.mem_commutant_iff]
  intro b hb
  refine (Commute.of_map (f := W.conjStarAlgEquiv) (EquivLike.injective _) ?_).eq
  rw [conjStarAlgEquiv_eq_map_right hW hb, hc, Commute, SemiconjBy, HilbertTensor.map_mul_map,
    HilbertTensor.map_mul_map, mul_one, one_mul, mul_one, one_mul]

/-- **Step 3.** The commutant of the two parts is the algebra of `I`. -/
private theorem commutant_le_algebras_of_cut [TopologicalSpace.SeparableSpace H]
    (hH : Module.finrank ℂ H ≠ 1) (hA : A.IsDiffeomorphismCovariant)
    (hv : A.HasUniqueVacuum) (hs : A.toCircleNet.HasSpatialSplit)
    (hi : A.toCircleNet.HasFiniteIndexPair) (hp : p ∈ I.compl)
    (hJ : (I.compl : Set (OnePoint ℝ)) \ {p} = (J₁ : Set (OnePoint ℝ)) ∪ J₂) :
    (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant ≤ A.algebras I := by
  obtain ⟨F, hF, c, hc, hb⟩ := hasFiniteIndex_of_cut hA hv hs hi hp hJ
  obtain ⟨s, hsI, hss, -⟩ := (hasSplitProperty_of_spatial hs).exists_isometries A.toCircleNet
    (fun K ↦ A.exists_forall_ne_smul_one hH K) I
  obtain ⟨m, hm⟩ := hF.exists_basis hc hb hsI hss
  have hθ (n : H →L[ℂ] H) (hn : n ∈ A.algebras I) : F (star m * n * m) ∈ A.algebras I :=
    (hF.canonical_hom hm).1 n (hF.le hn)
  let T : Submodule ℂ (H →L[ℂ] H) :=
    { carrier := {t | t ∈ (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant ∧
        ∀ n ∈ A.algebras I, n * t = t * F (star m * n * m)}
      add_mem' := fun hx hy ↦ ⟨add_mem hx.1 hy.1, fun n hn ↦ by
        rw [mul_add, add_mul, hx.2 n hn, hy.2 n hn]⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      smul_mem' := fun z x hx ↦
        ⟨(A.toCircleNet.twoArcAlgebra J₁ J₂).commutant.toStarSubalgebra.smul_mem hx.1 z,
          fun n hn ↦ by rw [mul_smul_comm, smul_mul_assoc, hx.2 n hn]⟩ }
  have hT {t : H →L[ℂ] H} : t ∈ T ↔ t ∈ (A.toCircleNet.twoArcAlgebra J₁ J₂).commutant ∧
      ∀ n ∈ A.algebras I, n * t = t * F (star m * n * m) := Iff.rfl
  have : FiniteDimensional ℂ T := hm.finiteDimensional_of_intertwine hF hc hb
    (fun z hz hz' ↦ exists_eq_smul_one_of_cut hA hv hs hi hp hJ hz hz') T fun t ht ↦ hT.mp ht
  have hmT : m ∈ T := hT.mpr ⟨hm.mem, fun n hn ↦ by
    rw [mul_assoc, hm.expand _ (mul_mem (hF.le hn) hm.mem)]⟩
  have hmI : m ∈ A.algebras I := by
    refine A.mem_algebras_of_finiteDimensional hA hs hi hp hJ T (fun y hy ↦ ?_)
      (fun u hu hK t ht ↦ ?_) hmT
    · have := CircleNet.mem_commutant_twoArcAlgebra.mp (hT.mp hy).1
      exact ⟨VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha ↦ (this.1 a ha).eq,
        VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha ↦ (this.2 a ha).eq⟩
    · refine hT.mpr ⟨conj_mem_commutant hK (hT.mp ht).1, fun n hn ↦ ?_⟩
      have h₁ : n * (u : H →L[ℂ] H) = u * n := VonNeumannAlgebra.mem_commutant_iff.mp hu n hn
      have h₂ : F (star m * n * m) * star (u : H →L[ℂ] H) = star (u : H →L[ℂ] H) *
          F (star m * n * m) :=
        VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hu) _ (hθ n hn)
      have h₃ := (hT.mp ht).2 n hn
      generalize F (star m * n * m) = θ at h₂ h₃ ⊢
      calc n * (u * t * star (u : H →L[ℂ] H)) = u * (n * t) * star (u : H →L[ℂ] H) := by
            simp only [← mul_assoc, h₁]
        _ = u * t * star (u : H →L[ℂ] H) * θ := by
            rw [h₃]
            simp only [mul_assoc, h₂]
  intro x hx
  rw [← hm.expand x hx]
  exact mul_mem hmI (hF.mem _ (mul_mem (star_mem hm.mem) hx))

end Cut

/-- A diffeomorphism covariant net with unique vacuum, the spatial split property and finite index
for one pair of arcs is strongly additive.
`module: strong-additivity-from-finite-index.main` -/
theorem LocalMobiusNet.IsDiffeomorphismCovariant.isStronglyAdditive
    [TopologicalSpace.SeparableSpace H] {A : LocalMobiusNet H}
    (hA : A.IsDiffeomorphismCovariant) (hv : A.HasUniqueVacuum)
    (hs : A.toCircleNet.HasSpatialSplit)
    (hi : A.toCircleNet.HasFiniteIndexPair) : A.toCircleNet.IsStronglyAdditive := by
  intro J J₁ J₂ p hp hJ
  have hsub {K : ProperArc} (hK : (K : Set (OnePoint ℝ)) ⊆ (J₁ : Set (OnePoint ℝ)) ∪ J₂) : K ≤ J :=
    (hK.trans hJ.symm.subset).trans sdiff_subset
  refine Subset.antisymm (fun b hb x hx ↦ ?_) ?_
  · by_cases hH : Module.finrank ℂ H = 1
    · -- every operator is a scalar
      have hΩ : A.vacuum ≠ 0 := norm_ne_zero_iff.mp (by simp [A.vacuum_norm])
      have h1 := (finrank_eq_one_iff_of_ne_zero' _ hΩ).mp hH
      obtain ⟨z, hz⟩ := h1 (x A.vacuum)
      obtain rfl : x = z • 1 := ContinuousLinearMap.ext fun ξ ↦ by
        obtain ⟨w, rfl⟩ := h1 ξ
        rw [map_smul, ← hz]
        exact smul_comm w z _
      simp
    · refine (A.locality J.disjoint_compl b hb x ?_).symm.eq
      refine commutant_le_algebras_of_cut hH hA hv hs hi (I := J.compl) (p := p)
        (by rwa [ProperArc.compl_compl]) (by rwa [ProperArc.compl_compl])
        (CircleNet.mem_commutant_twoArcAlgebra.mpr
          ⟨fun a ha ↦ hx a (.inl ha), fun a ha ↦ hx a (.inr ha)⟩)
  · rw [← (A.toCircleNet.algebras J).centralizer_centralizer]
    exact centralizer_subset (centralizer_subset (union_subset
      (A.algebras.monotone (hsub subset_union_left))
      (A.algebras.monotone (hsub subset_union_right))))

end CftAnyons
