/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.ClockSelector
public import CftAnyons.Defs.SparseClock
public import CftAnyons.Defs.SparsePrefixSpace

/-!
# Letters and gates of the sparse unit clock

The clock on `N = n * R` sites carries a spin word of length `n` in its payloads. Its Hamiltonian is
a sum of terms on one and two neighbouring sites. This file gives the matrices of these terms on
decorated letters, the Hamiltonian on the space of decorated words, and the operators that pass
between spin words and data words. No category enters here.

In every matrix the first index is the input and the second is the output.

## Main definitions

* `CftAnyons.UnitChart.Letter`, `CftAnyons.UnitChart.Words`: decorated letters and their words.
* `CftAnyons.UnitChart.selectorPair`, `hoppingPair`, `markSite`, `programSite`: the local matrices.
* `CftAnyons.UnitChart.wordHamiltonian`: the Hamiltonian on words.
* `CftAnyons.UnitChart.sparseInsert`, `programOnData`: spin operators on the data space.
* `CftAnyons.UnitChart.idleLetter`: the letters of the idle words.
* `CftAnyons.UnitChart.wordComparison`: the comparison map from spin words to idle words.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators
open ContinuousLinearMap

namespace CftAnyons.UnitChart

noncomputable section

/-- A decorated letter: a letter of the one-candidate clock on `n * R` sites together with a payload
of it. `db: sparse-clock-letter` -/
abbrev Letter (n R : ℕ) (V : Type*) :=
  Σ a : ClockLetter Unit (n * R), Payload n R V a

/-- The space of decorated words: the orthogonal sum of the word fibres over all clock words, legal
or not. `db: sparse-clock-word-space` -/
abbrev Words (n R : ℕ) (V : Type*) [Fintype V] :=
  PiLp 2 (Fibre n R V)

/-- The squared norm `Z = 1 + (2 N - 1) δ ^ 2`, `δ = N⁻²`, of the unnormalised kernel vector of the
clock on `N` sites. `db: clock-norm` -/
def clockNorm (N : ℕ) : ℝ := 1 + ((N : ℝ) + (N - 1 : ℕ)) * (((N : ℝ) ^ 2)⁻¹) ^ 2

open Classical in
/-- The matrix of the clock selector on two neighbouring sites: the cost `1` of a pair that is not
allowed, plus the Gram matrix of the move rows. There is one row for every decorated pair `x` and
every target `b` of a move from the letters of `x`. `db: selector-pair` -/
def selectorPair {n R : ℕ} {V : Type*} [Fintype V] (δ : ℝ) :
    Matrix (Fin 2 → Letter n R V) (Fin 2 → Letter n R V) ℂ := fun p q ↦
  let tags (x : Fin 2 → Letter n R V) := ((x 0).1, (x 1).1)
  let data (x : Fin 2 → Letter n R V) := List.ofFn (x 0).2.1 ++ List.ofFn (x 1).2.1
  (if p = q ∧ ¬ (p 0).1.Adj (p 1).1 then 1 else 0) +
    ∑ x : Fin 2 → Letter n R V, ∑ b : ClockLetter Unit (n * R) × ClockLetter Unit (n * R),
      if ClockLetter.Move (tags x) b then
        let weight : ℂ := match (x 0).1 with | .B0 _ => δ | _ => 1
        let row (y : Fin 2 → Letter n R V) : ℂ :=
          (if tags y = b ∧ data y = data x then 1 else 0) - (if y = x then weight else 0)
        star (row p) * row q
      else 0

open Classical in
/-- The matrix of mark hopping on two neighbouring sites: the entry is `-1` from `(B⁰, R)` to
`(R, B⁰)` and back when the data agree, and `0` otherwise. `db: hopping-pair` -/
def hoppingPair {n R : ℕ} {V : Type*} [Fintype V] :
    Matrix (Fin 2 → Letter n R V) (Fin 2 → Letter n R V) ℂ := fun p q ↦
  let data (x : Fin 2 → Letter n R V) := List.ofFn (x 0).2.1 ++ List.ofFn (x 1).2.1
  let hops (x y : Fin 2 → Letter n R V) :=
    (x 0).1 = .B0 () ∧ (x 1).1 = .R ∧ (y 0).1 = .R ∧ (y 1).1 = .B0 () ∧ data x = data y
  (-(if hops p q then 1 else 0) - (if hops q p then 1 else 0))

open Classical in
/-- The matrix of the mark cost at one site: diagonal, with the entry `2 - N⁻²` at the marks and `0`
at the other letters. `db: mark-site` -/
def markSite {n R : ℕ} {V : Type*} :
    Matrix (Fin 1 → Letter n R V) (Fin 1 → Letter n R V) ℂ := fun p q ↦
  if p = q ∧ (p 0).1.IsMark then ((2 - (((n * R : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) else 0

open Classical in
/-- The matrix of the program of `K` at the site `t`: between two final collecting heads it is
`Z / δ ^ 2` times the matrix element of `K` between the stored data, shifted by `t + 1` sites into
their physical order. All other entries are `0`. `db: program-site` -/
def programSite {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (t : Fin (n * R)) : Matrix (Fin 1 → Letter n R V) (Fin 1 → Letter n R V) ℂ := fun p q ↦
  let N := n * R
  let j := finRotate N t
  let S := wordShift N (Option V)
  match p 0, q 0 with
  | ⟨.G _ i _ _, x⟩, ⟨.G _ l _ _, y⟩ =>
    if hi : i + 1 = N then
      if hl : l + 1 = N then
        let dx : Fin N → Option V := fun a ↦ x.1 (Fin.cast hi.symm a)
        let dy : Fin N → Option V := fun a ↦ y.1 (Fin.cast hl.symm a)
        ((clockNorm N / (((N : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
          ⟪(S ^ (j : ℕ)) (EuclideanSpace.single dy 1),
            K ((S ^ (j : ℕ)) (EuclideanSpace.single dx 1))⟫_ℂ
      else 0
    else 0
  | _, _ => 0

/-- The clock Hamiltonian `s ^ 54 C + s ^ 20 (G - 2 (1 - Z⁻¹)) + B` on decorated words, `s = N ^ 2`,
with the clock selector `C`, the mark hopping `G` and the program `B` of `K`.
`db: clock-word-hamiltonian` -/
def wordHamiltonian {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) : Words n R V →L[ℂ] Words n R V :=
  let s : ℝ := ((n * R : ℕ) : ℝ) ^ 2
  s ^ 54 • clockSelector s⁻¹ (F := Fibre n R V) (M := fun e ↦ Fibre n R V e.src)
      (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ pairMap e.1.2.1) +
    s ^ 20 • (markHopping (F := Fibre n R V) (fun _ ↦ 1) (fun e ↦ pairMap e.1.2.1) -
      (2 * (1 - (clockNorm (n * R))⁻¹)) • 1) +
    blockDiag (program s⁻¹ K)

open Classical in
/-- The insertion of the spin words at the offset `s`: the letter of bin `i` goes to the site
`s + i * R` and all other sites are blank. `db: sparse-insertion` -/
def sparseInsert (n R d : ℕ) [NeZero n] (s : Fin R) :
    SpinWords n d →L[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)) :=
  ((EuclideanSpace.basisFun _ _).toBasis.constr ℂ fun w ↦
    EuclideanSpace.single (sparseWord s (w ∘ ZMod.finEquiv n)) (1 : ℂ)).toContinuousLinearMap

/-- The insertion sends the basis vector of a spin word to that of its sparse word.
`db: sparse-insertion` -/
theorem sparseInsert_single {n R d : ℕ} [NeZero n] (s : Fin R) (w : ZMod n → Fin d) :
    sparseInsert n R d s (EuclideanSpace.single w 1) =
      EuclideanSpace.single (sparseWord s (w ∘ ZMod.finEquiv n)) 1 := by
  classical
  have h := (EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.constr_basis ℂ
    (fun w ↦ EuclideanSpace.single (sparseWord s (w ∘ ZMod.finEquiv n)) (1 : ℂ)) w
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
  simp only [sparseInsert, LinearMap.coe_toContinuousLinearMap']
  convert h

/-- The operator `E₀ K E₀† + N (P - E₀ E₀†)` on the data space, with the insertion `E₀` at the
offset `0` and the projection `P` onto the sparse code. It is `K` on the spin words at the offset
`0`, the energy `N` on the rest of the code, and `0` off the code. `db: sparse-program` -/
def programOnData {n R d : ℕ} [NeZero n] (hR : 0 < R) (K : SpinWords n d →L[ℂ] SpinWords n d) :
    EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option (Fin d)) :=
  let E := sparseInsert n R d ⟨0, hR⟩
  let X := sparsePrefixSpace n R (Fin d) (n * R)
  haveI : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
  E ∘L K ∘L adjoint E +
    ((n * R : ℕ) : ℝ) • (X.subtypeL ∘L X.orthogonalProjectionOnto - E ∘L adjoint E)

/-- The letter of an idle word at a site with the datum `x`: the mark `B⁰` if the site is marked and
the letter `R` otherwise. `db: idle-letter` -/
def idleLetter {n R : ℕ} {V : Type*} (marked : Prop) [Decidable marked] (x : Option V) :
    Letter n R V :=
  if marked then ⟨.B0 (), ⟨fun _ ↦ x, trivial⟩⟩ else ⟨.R, ⟨fun _ ↦ x, trivial⟩⟩

/-- At a marked site the idle letter is `B⁰`. `db: idle-letter` -/
theorem idleLetter_pos {n R : ℕ} {V : Type*} {marked : Prop} [Decidable marked] (h : marked)
    (x : Option V) : (idleLetter marked x : Letter n R V) = ⟨.B0 (), ⟨fun _ ↦ x, trivial⟩⟩ :=
  dite_eq_left h

/-- At an unmarked site the idle letter is `R`. `db: idle-letter` -/
theorem idleLetter_neg {n R : ℕ} {V : Type*} {marked : Prop} [Decidable marked] (h : ¬ marked)
    (x : Option V) : (idleLetter marked x : Letter n R V) = ⟨.R, ⟨fun _ ↦ x, trivial⟩⟩ :=
  dite_eq_right h

open Classical in
/-- The comparison map from the spin words of length `n` to the decorated words on `n * R` sites. It
sends the basis vector of a spin word to the normalised sum, over the position of the mark, of the
idle words that carry the spin word at the offset `0`. `db: word-comparison` -/
def wordComparison {n R d : ℕ} [NeZero n] (hR : 0 < R) : SpinWords n d →L[ℂ] Words n R (Fin d) :=
  ∑ w : ZMod n → Fin d,
    let u (j i : Fin (n * R)) : Letter n R (Fin d) :=
      idleLetter (i = j) (sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) i)
    toSpanSingleton ℂ (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) • ∑ j : Fin (n * R),
      (PiLp.single 2 (fun i ↦ (u j i).1) (EuclideanSpace.single (fun i ↦ (u j i).2) 1) :
        Words n R (Fin d))) ∘L
      innerSL ℂ (EuclideanSpace.single w (1 : ℂ) : SpinWords n d)

open Classical in
/-- The comparison map on the basis vector of a spin word. `db: word-comparison` -/
theorem wordComparison_single {n R d : ℕ} [NeZero n] (hR : 0 < R) (w : ZMod n → Fin d) :
    wordComparison hR (EuclideanSpace.single w 1) =
      let u (j i : Fin (n * R)) : Letter n R (Fin d) :=
        idleLetter (i = j) (sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) i)
      ((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) • ∑ j : Fin (n * R),
        (PiLp.single 2 (fun i ↦ (u j i).1) (EuclideanSpace.single (fun i ↦ (u j i).2) 1) :
          Words n R (Fin d)) := by
  simp only [wordComparison, sum_apply]
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hv
    simp [EuclideanSpace.inner_single_left, hv]
  · simp

-- The idle mark hops one site forward with the entry `-1`, and the data stay in place.
example {n R : ℕ} {V : Type*} [Fintype V] (x y : Option V) :
    hoppingPair (n := n) (R := R) ![idleLetter True x, idleLetter False y]
      ![idleLetter False x, idleLetter True y] = -1 := by
  simp [hoppingPair, idleLetter, payloadLength]

end

end CftAnyons.UnitChart
