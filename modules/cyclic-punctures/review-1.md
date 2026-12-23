# Review 1 of cyclic-punctures
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

All five outputs are true, and words and Lean types agree. The matched twist is χ(g), not its conjugate. No blocker, no major, 3 minor, 3 nits.

## Findings

1. **minor**, output `signs` and the notes ("The convention is tested in signs"): the output does not test the convention.
   Its clause (16) does not state the half-braidings of z and z'. Both lie on the same line, so exchanging the names z and z' exchanges the
   two signs: the clause for (e^{-2πi/16}, e^{2πi/16}) and the one for the opposite signs imply each other (checked in Lean). With the
   opposite convention, itw = χ(g), clause (16) would hold word for word, with z = z_{1,χ⁻¹}. Clause (2) has twist −1 and does not see the
   sign either. What (16) does show is true and useful: a line has two punctures with different twists, and no spin fits both. The
   convention is fixed by `family`, where (a) and (d) speak of the same puncture. The outputs `matching` and `sixteen` do not state the
   half-braiding either.
   Repair, one of two. (i) In the notes: "The convention is fixed by family, (a) with (d). signs shows that the two characters are told
   apart." (ii) Better, make `signs` a test. Add to (16) that z = (a_1, b) with b at the line of degree 1 equal to the exchange times
   e^{2πi/16}, and that z matches 1/16; for z' the factor e^{-2πi/16} and the spin −1/16. This type elaborates:
   ```
   ∃ (b : HalfBraiding l) (z : Puncture (GradedHilb (Multiplicative (ZMod 16)))), z.obj.obj = ⟨l, b⟩ ∧
     (∀ x y, mat (b.β l).hom x y = Complex.exp (2 * Real.pi / 16 * Complex.I)) ∧
     IsTwistMatching (fun _ : Unit ↦ z) (fun _ ↦ 1 / 16)      -- l = point (Multiplicative.ofAdd 1)
   ```
   The proof is <1>1, <1>4 and <1>8, no new idea. The factor at degree 1 fixes the one at degree 15 by the hexagon, so the wrong
   convention would make the clause false.

2. **minor**, inputs: two definitions occur in the types and are not listed. `unit-site-object` (`u.unitaryObj` in `sixteen`) and
   `graded-hom-matrix` (`mat` in `family`).
   Repair: add both as inputs. For the first, `u.obj.1` in place of `u.unitaryObj.obj.1` also does it. That is the form of
   charged-letters.exists_site, and the two are equal by definition.

3. **minor**, input `graded-minus-one-puncture.puncture`: listed and not used. Step <1>11 (2) proves the clause again from <1>4; the
   \mref in the statement is only a comparison. Clause (2) is moreover a weaker form of that verified output.
   Repair: prove (2) by citing the input, which is one line, or drop clause (2) and the input. If it stays for comparison, <1>11 (2) should
   say that the input is not used.

4. **nit**, notes: "(−1, sign) ... has the half-braiding and the twist of graded-minus-one-puncture". True by the Lean construction there
   (`signedSwap`), but no output of either module states that half-braiding. "has the line and the twist" is what is stated.

5. **nit**, notes: the notes say that ruling 1 was extended to this module on 2026-12-23. briefs/goals-2026-12-23.md names only G1, G4 and
   G6, and STRANDS.md only announces G12. The advisor should record the extension there.

6. **nit**, statement of `family`, last sentence: "matches the spin s if χ(g) = e^{2πis}" holds with "if and only if", because 1_{a_g} ≠ 0.

## The points of the task

**Sign.** Derived from the Lean form `inverseTwist_def`, not from <1>4: (ρ)⁻¹ ≫ a ◁ ε† ≫ α⁻¹ ≫ (β a') ▷ a ≫ ε ▷ a ≫ λ. Mathlib's
`ExactPairing a a'` has ε : a' ⊗ a ⟶ 1, and `HalfBraiding.β U : a ⊗ U ≅ U ⊗ a`. So
v ↦ v ⊗ (v'⊗v) ↦ (v⊗v') ⊗ v ↦ χ(deg v') (v'⊗v) ⊗ v ↦ χ(deg v') v, and deg v' = g⁻¹ because ε† preserves degrees. Hence
itw = χ(g⁻¹) = χ(g)⁻¹. `IsTwistMatching.twist` is e^{2πis} • itw = 1, so e^{2πis} = χ(g). In `family` (a), `x.2` is the basis vector of X,
so the factor is χ(deg x) for a ⊗ X → X ⊗ a, as in the words. For {1, −1} this gives −1, as in the verified module.

**Edge cases.** Trivial group: the only pair is (1,1), (c) is empty, (d) reads 1 = 1. z_{1,1} need not be the unit puncture, and nothing
says so. Empty family: `matching` and `rational` reduce to the unit puncture; in <1>9 the empty product gives n = 2, and m = 1. Equal
spins: the r_i separate them. Spin 0 and integer spins: k_i ≡ 0, but χ ≠ 1 because n ≥ 2, so the pair is not (1,1) even at (0,0).
Negative spins: k_i is an integer read modulo n. Infinite I in `matching` is allowed and harmless: with G finite no injective p exists.

**Steps.** <1>1 to <1>11 follow from what they cite. The hypothesis of minus-one-matching.option is morphisms from the unit into ζ_i, which
is the second half of (c); the other direction is proved inside that lemma. <1>6 uses that `Puncture.unit` has the half-braiding λ ≫ ρ⁻¹,
which is the exchange with factor 1.

**Notes.** The remark that every finite list of rational spins is matched is right. What is said to follow for uniform-inverse-sectors is
right too: `site` and `main` there take any unitary fusion category, a finite list with `IsSectorOf`, and a matching with the spin 0 of the
vacuum added, which is what `rational` gives for `(S i).spin = s i`. "Sector" is meant as in sector-of-net, irreducible and with trace-class
heat, and "realised" as in sectors-realised. For the form `chiral` the heats must also generate the rotations. The other notes, on
(g, χ⁻¹), on the simple objects of the centre and on `sixteen`, are correct.

## Checked

- All five types elaborate (the prover's file lean/scratch/CP.lean, with `sorry`). The symmetry of finding 1 is proved in Lean and the type
  proposed there elaborates, on a scratch file that is removed.
- Numerically, on the formula derived above: χ(g) · itw = 1 for all g and χ of ℤ/n, n ≤ 16. The construction of <1>9 for the empty list,
  (0), (0,0,0), (1,−1,5) and (−1/3, 2/3, 1/16, 1/2, 1/2).
- `scripts/db.py check` passes. It does not report findings 2 and 3.
- Not checked: the Lean proof, which did not exist yet. The corollary for uniform-inverse-sectors was read against the types and not
  composed in Lean. The module has no prose.tex.
