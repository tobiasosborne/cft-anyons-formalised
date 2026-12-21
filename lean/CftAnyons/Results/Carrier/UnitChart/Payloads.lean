/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.UnitChart.PairMap
public import CftAnyons.Defs.ClockKernelVector
public import CftAnyons.Defs.SparsePrefixSpace

/-! # Mark-relative payload coordinates -/

@[expose] public section

namespace CftAnyons.UnitChart

open Module

variable {n R : ℕ} {V : Type*}

local notation "N" => n * R
local notation "Path" => clockPathWord ()
local notation "Data" => Fin (n * R) → Option V

private def prefixLength : ClockStep N → ℕ
  | .branch k => k + 2
  | _ => 0

private def boundary (l i : ℕ) : ℕ := if i < l then 0 else i

private theorem prefixLength_le (s : ClockStep N) : prefixLength s ≤ N := by
  cases s with
  | branch k => have := k.isLt; change k.val + 2 ≤ N; omega
  | _ => exact Nat.zero_le _

private theorem boundary_mono (l : ℕ) : Monotone (boundary l) := by
  intro i j hij
  unfold boundary
  split_ifs <;> omega

private theorem boundary_le (l i : ℕ) : boundary l i ≤ i := by
  unfold boundary
  split_ifs <;> omega

private theorem path_length (j : Fin N) (s : ClockStep N) (i : Fin N) :
    payloadLength (Path j s i) =
      boundary (prefixLength s) (((i - j : Fin N) : ℕ) + 1) -
      boundary (prefixLength s) ((i - j : Fin N) : ℕ) := by
  cases s with
  | branch k =>
    rw [prefixLength]
    unfold boundary
    by_cases h₁ : ((i - j : Fin N) : ℕ) + 1 < k.val + 2 <;>
      by_cases h₂ : ((i - j : Fin N) : ℕ) < k.val + 2
    all_goals
      simp only [h₁, h₂, ite_true, ite_false, clockPathWord]
      split_ifs <;> simp only [payloadLength] <;> omega
  | _ =>
    simp only [clockPathWord, prefixLength, boundary, Nat.not_lt_zero, ite_false,
      Nat.add_sub_cancel_left]
    split_ifs <;> rfl

private theorem path_head {j i : Fin N} {s : ClockStep N} {k : ℕ} {hk hk'}
    (h : Path j s i = .G () k hk hk') :
    prefixLength s = k + 1 ∧ ((i - j : Fin N) : ℕ) = k := by
  cases s <;> simp only [clockPathWord, prefixLength] at h ⊢
  all_goals split_ifs at h
  cases h; omega

private theorem payload_property {a : ClockLetter Unit N}
    (x : Fin (payloadLength a) → Option V)
    (hx : ∀ (k : ℕ) (hk : 1 ≤ k) (hk' : k + 1 ≤ N) (h : a = .G () k hk hk'),
      ∃ (s : Fin R) (u : Fin n → V),
        ∀ t, x t = sparseWord s u (Fin.castLE hk' (Fin.cast (by rw [h]; rfl) t))) :
    ∃ p : Payload n R V a, p.1 = x := by
  cases a <;> try exact ⟨⟨x, trivial⟩, rfl⟩
  case G q k hk hk' =>
    cases q
    exact ⟨⟨x, hx k hk hk' rfl⟩, rfl⟩

private def load (j : Fin N) (s : ClockStep N)
    (d : {d : Data // ∃ (r : Fin R) (u : Fin n → V),
      ∀ t : Fin N, (t : ℕ) < prefixLength s → d t = sparseWord r u t})
    (i : Fin N) : Payload n R V (Path j s i) := by
  let l := prefixLength s
  let a := boundary l ((i - j : Fin N) : ℕ)
  let b := boundary l (((i - j : Fin N) : ℕ) + 1)
  have hab : a ≤ b := boundary_mono l (Nat.le_succ _)
  have hb : b ≤ N := (boundary_le _ _).trans (i - j).isLt
  have hn : payloadLength (Path j s i) = b - a := path_length j s i
  let data (t : Fin (payloadLength (Path j s i))) : Option V :=
    d.1 ⟨a + t, by have := t.isLt; omega⟩
  have hp : ∀ (k : ℕ) (hk : 1 ≤ k) (hk' : k + 1 ≤ N)
      (h : Path j s i = .G () k hk hk'),
      ∃ (r : Fin R) (u : Fin n → V),
        ∀ t, data t = sparseWord r u (Fin.castLE hk' (Fin.cast (by rw [h]; rfl) t)) := by
    intro k hk hk' h
    obtain ⟨hl, hi⟩ := path_head h
    obtain ⟨r, u, hd⟩ := d.2
    have ha : a = 0 := by simp [a, l, boundary, hl, hi]
    refine ⟨r, u, fun t ↦ ?_⟩
    have hh : payloadLength (Path j s i) = k + 1 := congrArg payloadLength h
    have ht : (t : ℕ) < k + 1 := t.isLt.trans_le hh.le
    have he : (⟨a + (t : ℕ), by omega⟩ : Fin N) =
        Fin.castLE hk' (Fin.cast (by rw [h]; rfl) t) := Fin.ext (by simp [ha])
    exact (congrArg d.1 he).trans (hd _ (by simpa [hl] using ht))
  exact ⟨data, by
    obtain ⟨p, hp⟩ := payload_property data hp
    rw [← hp]
    exact p.2⟩

private theorem load_list (j : Fin N) (s : ClockStep N)
    (d : {d : Data // ∃ (r : Fin R) (u : Fin n → V),
      ∀ t : Fin N, (t : ℕ) < prefixLength s → d t = sparseWord r u t})
    (i : Fin N) :
    List.ofFn (load j s d i).1 = (List.ofFn d.1).extract
      (boundary (prefixLength s) ((i - j : Fin N) : ℕ))
      (boundary (prefixLength s) (((i - j : Fin N) : ℕ) + 1)) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.extract_eq_take_drop, List.length_take, List.length_drop,
      List.length_ofFn, path_length]
    have := boundary_le (prefixLength s) (((i - j : Fin N) : ℕ) + 1)
    have := (i - j).isLt
    omega
  · intro a ha hb
    simp [load, List.getElem_take, List.getElem_drop]

private def readSite [NeZero N] (j : Fin N) (s : ClockStep N) (t : Fin N) : Fin N :=
  j + if h : (t : ℕ) < prefixLength s then ⟨prefixLength s - 1, by
    have := prefixLength_le s
    omega⟩ else t

private theorem readSite_bounds [NeZero N] (j : Fin N) (s : ClockStep N) (t : Fin N) :
    boundary (prefixLength s) ((readSite j s t - j : Fin N) : ℕ) ≤ (t : ℕ) ∧
    (t : ℕ) < boundary (prefixLength s) (((readSite j s t - j : Fin N) : ℕ) + 1) := by
  simp only [readSite, add_sub_cancel_left]
  split_ifs with h
  · have hlo : prefixLength s ≠ 0 := by omega
    change boundary (prefixLength s) (prefixLength s - 1) ≤ _ ∧
      _ < boundary (prefixLength s) (prefixLength s - 1 + 1)
    unfold boundary
    split_ifs <;> omega
  · unfold boundary
    split_ifs <;> omega

private def read [NeZero N] (j : Fin N) (s : ClockStep N)
    (x : ∀ i, Payload n R V (Path j s i)) (t : Fin N) : Option V :=
  let i := readSite j s t
  (x i).1 ⟨t.val - boundary (prefixLength s) ((i - j : Fin N) : ℕ), by
    rw [path_length]
    obtain ⟨h₁, h₂⟩ := readSite_bounds j s t
    dsimp only [i]
    omega⟩

private theorem read_load [NeZero N] (j : Fin N) (s : ClockStep N)
    (d : {d : Data // ∃ (r : Fin R) (u : Fin n → V),
      ∀ t : Fin N, (t : ℕ) < prefixLength s → d t = sparseWord r u t}) :
    read j s (load j s d) = d.1 := by
  funext t
  unfold read load
  apply congrArg d.1
  apply Fin.ext
  exact Nat.add_sub_of_le (readSite_bounds j s t).1

private theorem readSite_eq [NeZero N] (j : Fin N) (s : ClockStep N) (i : Fin N) (t : Fin N)
    (h₁ : boundary (prefixLength s) ((i - j : Fin N) : ℕ) ≤ t.val)
    (h₂ : t.val < boundary (prefixLength s) (((i - j : Fin N) : ℕ) + 1)) :
    readSite j s t = i := by
  unfold readSite
  obtain ⟨g₁, g₂⟩ := readSite_bounds j s t
  have hm := boundary_mono (prefixLength s)
  have he : ((readSite j s t - j : Fin N) : ℕ) = ((i - j : Fin N) : ℕ) := by
    rcases lt_trichotomy ((readSite j s t - j : Fin N) : ℕ) ((i - j : Fin N) : ℕ) with
      h | h | h
    · exact False.elim (Nat.not_lt_of_ge (le_trans (hm h) h₁) g₂)
    · exact h
    · exact False.elim (Nat.not_lt_of_ge (le_trans (hm h) g₁) h₂)
  simpa only [readSite] using (sub_left_inj.mp (Fin.ext he))

private theorem load_read [NeZero N] (j : Fin N) (s : ClockStep N)
    (x : ∀ i, Payload n R V (Path j s i))
    (h : ∃ (r : Fin R) (u : Fin n → V),
      ∀ t : Fin N, (t : ℕ) < prefixLength s → read j s x t = sparseWord r u t) :
    load j s ⟨read j s x, h⟩ = x := by
  funext i
  apply Subtype.ext
  funext z
  let a := boundary (prefixLength s) ((i - j : Fin N) : ℕ)
  let b := boundary (prefixLength s) (((i - j : Fin N) : ℕ) + 1)
  have hz : z.val < b - a := (path_length j s i) ▸ z.isLt
  have hb : b ≤ N := (boundary_le _ _).trans (i - j).isLt
  let t : Fin N := ⟨a + z, by omega⟩
  have he : readSite j s t = i := readSite_eq _ _ _ _ (by dsimp [t]; omega)
    (by change a + z.val < b; omega)
  have key (i' : Fin N) (z' : Fin (payloadLength (Path j s i')))
      (hi : i' = i) (hz' : z'.val = z.val) : (x i').1 z' = (x i).1 z := by
    subst i'
    rw [Fin.ext hz']
  change read j s x t = (x i).1 z
  unfold read
  dsimp only
  apply key _ _ he
  simp only [he, t, a, Nat.add_sub_cancel_left]

private theorem stored_head {a : ClockLetter Unit N} {k : ℕ} {hk hk'}
    (h : a = .G () k hk hk') (x : Payload n R V a) :
    ∃ (r : Fin R) (u : Fin n → V), ∀ z : Fin (payloadLength a),
      x.1 z = sparseWord r u (Fin.castLE hk' (Fin.cast (congrArg payloadLength h) z)) := by
  subst a
  exact x.2

private theorem read_sparse [NeZero N] [Nonempty V] (hR : 0 < R)
    (j : Fin N) (s : ClockStep N) (x : ∀ i, Payload n R V (Path j s i)) :
    ∃ (r : Fin R) (u : Fin n → V),
      ∀ t : Fin N, (t : ℕ) < prefixLength s → read j s x t = sparseWord r u t := by
  classical
  cases s with
  | branch k =>
    have hk := k.isLt
    let i := j + (⟨k.val + 1, by omega⟩ : Fin N)
    have hi : ((i - j : Fin N) : ℕ) = k.val + 1 := by
      simp only [i, add_sub_cancel_left]
    have hletter : Path j (.branch k) i = .G () (k.val + 1) (by omega) (by omega) := by
      simp [clockPathWord, hi]
    obtain ⟨r, u, hu⟩ := stored_head hletter (x i)
    refine ⟨r, u, fun t ht ↦ ?_⟩
    have hsite : readSite j (.branch k) t = i := by
      unfold readSite
      rw [dite_eq_left ht]
      rfl
    have key (i' : Fin N) (z : Fin (payloadLength (Path j (.branch k) i')))
        (he : i' = i) (hz : z.val = t.val) : (x i').1 z = sparseWord r u t := by
      subst i'
      rw [hu]
      exact congrArg (sparseWord r u) (Fin.ext hz)
    unfold read
    dsimp only
    apply key _ _ hsite
    simp [hsite, hi, prefixLength, boundary]
  | _ => exact ⟨⟨0, hR⟩, fun _ ↦ Classical.choice ‹Nonempty V›, fun _ ht ↦
      False.elim (Nat.not_lt_zero _ ht)⟩

private def payloadEquiv [NeZero N] [Nonempty V] (hR : 0 < R) (j : Fin N) (s : ClockStep N) :
    (∀ i, Payload n R V (Path j s i)) ≃
      {d : Data // ∃ (r : Fin R) (u : Fin n → V),
        ∀ t : Fin N, (t : ℕ) < prefixLength s → d t = sparseWord r u t} where
  toFun x := ⟨read j s x, read_sparse hR j s x⟩
  invFun := load j s
  left_inv x := load_read j s x _
  right_inv d := Subtype.ext (read_load j s d)


section
variable [Fintype V] [DecidableEq V] [Nonempty V] [NeZero (n * R)]

open Classical in
private noncomputable def fibreCoordinates (hR : 0 < R) (j : Fin N) (s : ClockStep N) :
    Fibre n R V (Path j s) →ₗᵢ[ℂ] EuclideanSpace ℂ Data :=
  let b := EuclideanSpace.basisFun (∀ i, Payload n R V (Path j s i)) ℂ
  let e := payloadEquiv (V := V) hR j s
  let f : (∀ i, Payload n R V (Path j s i)) → EuclideanSpace ℂ Data :=
    fun x ↦ EuclideanSpace.single (e x).1 1
  let T := b.toBasis.constr ℂ f
  have he : T ∘ b.toBasis = f := funext fun x ↦ Basis.constr_basis _ _ _ x
  have hf : Orthonormal ℂ f :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp _ (Subtype.val_injective.comp e.injective)
  T.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (by rw [he]; exact hf)

set_option backward.isDefEq.respectTransparency false in
open Classical in
private theorem fibreCoordinates_single (hR : 0 < R) (j : Fin N) (s : ClockStep N)
    (x : ∀ i, Payload n R V (Path j s i)) :
    fibreCoordinates hR j s (EuclideanSpace.single x 1) =
      EuclideanSpace.single ((payloadEquiv hR j s x).1) 1 := by
  rw [fibreCoordinates, LinearMap.coe_isometryOfOrthonormal, ← EuclideanSpace.basisFun_apply,
    ← OrthonormalBasis.coe_toBasis, Basis.constr_basis]

set_option backward.isDefEq.respectTransparency false in
private theorem fibreCoordinates_range (hR : 0 < R) (j : Fin N) (s : ClockStep N) :
    (fibreCoordinates (V := V) hR j s).toLinearMap.range =
      sparsePrefixSpace n R V (prefixLength s) := by
  classical
  rw [fibreCoordinates, LinearMap.isometryOfOrthonormal_toLinearMap, Basis.constr_range,
    sparsePrefixSpace]
  congr 1
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl, (payloadEquiv hR j s x).2⟩
  · rintro ⟨d, rfl, hd⟩
    obtain ⟨x, hx⟩ := (payloadEquiv (V := V) hR j s).surjective ⟨d, hd⟩
    exact ⟨x, congrArg (fun z ↦ EuclideanSpace.single z.1 1) hx⟩

omit [NeZero (n * R)] in
private theorem prefixSpace_zero (hR : 0 < R) :
    sparsePrefixSpace n R V 0 = ⊤ := by
  classical
  apply eq_top_iff.mpr
  rw [← (EuclideanSpace.basisFun Data ℂ).toBasis.span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨d, rfl⟩
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, sparsePrefixSpace]
  exact Submodule.subset_span ⟨d, rfl, ⟨0, hR⟩, fun _ ↦ Classical.choice ‹Nonempty V›,
    fun t ht ↦ False.elim (Nat.not_lt_zero t.val ht)⟩

private theorem extract_append {α : Type*} (d : List α) {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) : d.extract a b ++ d.extract b c = d.extract a c := by
  simp only [List.extract_eq_take_drop]
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop,
    Nat.add_sub_of_le hab]

private theorem pairMap_coordinates (hR : 0 < R) (j a : Fin N) (s t : ClockStep N)
    (hlen : prefixLength s ≤ prefixLength t)
    (hp : prefixLength s = prefixLength t ∨
      let r := ((a - j : Fin N) : ℕ)
      r + 1 < N ∧ ∀ z, z ≠ r + 1 → boundary (prefixLength s) z = boundary (prefixLength t) z)
    (v : Fibre n R V (Path j t)) :
    fibreCoordinates hR j s (pairMap a v) = fibreCoordinates hR j t v := by
  classical
  let bs := (EuclideanSpace.basisFun (∀ i, Payload n R V (Path j t i)) ℂ).toBasis
  let f : Fibre n R V (Path j t) →ₗ[ℂ] EuclideanSpace ℂ Data :=
    (fibreCoordinates (V := V) hR j s).toLinearMap ∘ₗ (pairMap a).toLinearMap
  have he : f = (fibreCoordinates (V := V) hR j t).toLinearMap := by
    apply bs.ext
    intro x
    rw [show bs x = EuclideanSpace.single x 1 from EuclideanSpace.basisFun_apply _ _ _]
    change fibreCoordinates hR j s (pairMap a (EuclideanSpace.single x 1)) =
      fibreCoordinates hR j t (EuclideanSpace.single x 1)
    let d := payloadEquiv hR j t x
    let d' : {d : Data // ∃ (r : Fin R) (u : Fin n → V),
        ∀ i : Fin N, i.val < prefixLength s → d i = sparseWord r u i} :=
      ⟨d.1, by obtain ⟨r, u, hd⟩ := d.2; exact ⟨r, u, fun i h ↦ hd i (h.trans_le hlen)⟩⟩
    let y := load j s d'
    have hxl (i : Fin N) := load_list j t d i
    have hyl (i : Fin N) := load_list j s d' i
    have hx : load j t d = x := (payloadEquiv hR j t).left_inv x
    have hy : payloadEquiv hR j s y = d' := (payloadEquiv hR j s).right_inv d'
    have hsame (i : Fin N) (hi₁ : i ≠ a) (hi₂ : i ≠ finRotate N a) :
        List.ofFn (x i).1 = List.ofFn (y i).1 := by
      rw [← hx, hxl, hyl]
      rcases hp with h | ⟨hn, hb⟩
      · simp only [h, d']
      have hnext : ((finRotate N a - j : Fin N) : ℕ) = ((a - j : Fin N) : ℕ) + 1 := by
        rw [finRotate_apply, add_comm a 1, add_sub_assoc, add_comm 1 (a - j)]
        simp only [Fin.add_def, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hn]
      have hne₁ : ((i - j : Fin N) : ℕ) ≠ ((a - j : Fin N) : ℕ) + 1 :=
        fun h ↦ hi₂ (sub_left_inj.mp (Fin.ext (h.trans hnext.symm)))
      have hne₂ : ((i - j : Fin N) : ℕ) + 1 ≠ ((a - j : Fin N) : ℕ) + 1 :=
        fun h ↦ hi₁ (sub_left_inj.mp (Fin.ext (Nat.add_right_cancel h)))
      rw [hb _ hne₁, hb _ hne₂]
    have hpair : List.ofFn (x a).1 ++ List.ofFn (x (finRotate N a)).1 =
        List.ofFn (y a).1 ++ List.ofFn (y (finRotate N a)).1 := by
      rw [← hx, hxl, hxl, hyl, hyl]
      rcases hp with h | ⟨hn, hb⟩
      · simp only [h, d']
      have hnext : ((finRotate N a - j : Fin N) : ℕ) = ((a - j : Fin N) : ℕ) + 1 := by
        rw [finRotate_apply, add_comm a 1, add_sub_assoc, add_comm 1 (a - j)]
        simp only [Fin.add_def, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hn]
      rw [hnext, extract_append _ (boundary_mono _ (Nat.le_succ _))
        (boundary_mono _ (Nat.le_succ _)),
        extract_append _ (boundary_mono _ (Nat.le_succ _)) (boundary_mono _ (Nat.le_succ _)),
        hb _ (by omega), hb _ (by omega)]
    rw [pairMap_single a x y hsame hpair, fibreCoordinates_single, fibreCoordinates_single, hy]
  exact congrArg (fun T : Fibre n R V (Path j t) →ₗ[ℂ] EuclideanSpace ℂ Data ↦ T v) he

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- Each path fibre has a mark-relative data isometry. Its range is the full data space for
an ordinary path word and the corresponding prefix space for a branch word. The basis formula
records the data interval stored at each site. `module: unit-chart.chart` -/
theorem exists_fibreCoordinates (hR : 0 < R) :
    ∃ B : ∀ (j : Fin N) (s : ClockStep N), Fibre n R V (Path j s) →ₗᵢ[ℂ] EuclideanSpace ℂ Data,
      (∀ j s, (B j s).toLinearMap.range = match s with
        | .branch k => sparsePrefixSpace n R V (k + 2)
        | _ => ⊤) ∧
      (∀ j s (x : ∀ i, Payload n R V (Path j s i)),
        ∃ d : Data, B j s (EuclideanSpace.single x 1) = EuclideanSpace.single d 1 ∧
          ∀ i, let l := match s with | .branch k => (k : ℕ) + 2 | _ => 0
               let b := fun i : ℕ ↦ if i < l then 0 else i
               List.ofFn (x i).1 = (List.ofFn d).extract
                 (b ((i - j : Fin N) : ℕ)) (b (((i - j : Fin N) : ℕ) + 1))) ∧
      (∀ j a s t,
        (match s, t with
        | .idle, .sweep _ | .sweep _, .sweep _ | .done, .sweep _ => True
        | .idle, .branch k => k.val = 0 ∧ a = j
        | .branch k, .branch k' => k'.val = k.val + 1 ∧ ((a - j : Fin N) : ℕ) = k.val + 1
        | _, _ => False) →
        ∀ v : Fibre n R V (Path j t), B j s (pairMap a v) = B j t v) := by
  refine ⟨fibreCoordinates hR, fun j s ↦ ?_, fun j s x ↦ ?_, fun j a s t h v ↦ ?_⟩
  · rw [fibreCoordinates_range]
    cases s <;> first | rfl | exact prefixSpace_zero hR
  · refine ⟨(payloadEquiv hR j s x).1, fibreCoordinates_single hR j s x, fun i ↦ ?_⟩
    have h := load_list j s (payloadEquiv hR j s x) i
    rw [show load j s (payloadEquiv hR j s x) = x from (payloadEquiv hR j s).left_inv x] at h
    cases s <;> exact h
  · apply pairMap_coordinates hR
    · cases s <;> cases t <;> simp_all [prefixLength]
    · cases s <;> cases t <;> simp_all only [prefixLength, true_or]
      · obtain ⟨hk, rfl⟩ := h
        have hn := prefixLength_le (.branch ‹Fin (N - 1)›)
        rw [prefixLength, hk] at hn
        right
        simp only [sub_self, Fin.val_zero]
        refine ⟨by omega, fun z hz ↦ ?_⟩
        unfold boundary
        split_ifs <;> omega
      · obtain ⟨hk, ha⟩ := h
        right
        have ht := ‹Fin (N - 1)›.isLt
        refine ⟨by omega, fun z hz ↦ ?_⟩
        unfold boundary
        split_ifs <;> omega

end

/-- A one-letter interval of a word is its letter at the left endpoint.
`module: unit-chart.chart` -/
theorem ofFn_extract_single {m : ℕ} {D : Type*} (d : Fin m → D) (i : Fin m) :
    (List.ofFn d).extract i.val (i.val + 1) = [d i] := by
  apply List.ext_getElem
  · have hi := i.isLt
    simp [List.length_take, List.length_drop, Nat.min_eq_left (show 1 ≤ m - i.val by omega)]
  · intro j hj hj'
    have h : j = 0 := by simpa using hj'
    subst j
    simp [List.getElem_take, List.getElem_drop]

/-- Every physical data word has an idle payload family.
`module: unit-chart.chart` -/
theorem exists_idlePayloads [NeZero N] [Nonempty V] (hR : 0 < R)
    (j : Fin N) (d : Data) :
    ∃ x : ∀ i, Payload n R V (Path j .idle i), ∀ i, List.ofFn (x i).1 = [d i] := by
  let d' : {d : Data // ∃ (r : Fin R) (u : Fin n → V),
      ∀ t : Fin N, (t : ℕ) < prefixLength (n := n) (R := R) .idle → d t = sparseWord r u t} :=
    ⟨fun i ↦ d (j + i), ⟨⟨0, hR⟩, fun _ ↦ Classical.choice ‹Nonempty V›,
      fun i hi ↦ False.elim (Nat.not_lt_zero i.val hi)⟩⟩
  refine ⟨load j .idle d', fun i ↦ ?_⟩
  rw [load_list]
  simp only [prefixLength, boundary, Nat.not_lt_zero, ite_false, ofFn_extract_single, d',
    add_sub_cancel]

/-- A collecting head in a path word records its branch index and its relative position.
`module: unit-chart.chart` -/
theorem path_head_index {m : ℕ} {j i : Fin m} {s : ClockStep m} {q : Unit} {k : ℕ}
    {hk hk'} (h : clockPathWord () j s i = .G q k hk hk') :
    ∃ l : Fin (m - 1), s = .branch l ∧ k = l.val + 1 ∧ ((i - j : Fin m) : ℕ) = k := by
  cases s <;> simp only [clockPathWord] at h
  all_goals split_ifs at h
  cases h
  exact ⟨_, rfl, rfl, by assumption⟩

end CftAnyons.UnitChart
