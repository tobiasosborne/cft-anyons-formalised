# Review 1 of two-branch-net
Reviewer: Claude Opus 5.6 (high, fresh context). Prover: Claude Opus 5.6 (high). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, notation. The interface writes $\mathcal B$ for the net, the two texts write $B$. Use one letter.
2. **nit**, <1>10, for the Lean prover. The step works with $\MajSp{J}$, whose definition \dref{majorana-space} is not a declared input. It is reached through \dref{two-branch-space}, and only the facts that it is a real subspace and the output `exhaust` are used. Nothing has to change if the Lean file imports the definition through `Defs`.
3. **nit**, <1>9, for the Lean prover. No new topology is needed. `ProperArc.CompactlyInside.exists_turns` in `Defs/CircleNet.lean` proves the case of one arc, from `turnArc_of_cut`. Apply `turnArc_of_cut` to I, J₁ and J₂ with one common cut in the interior of the complement of I, and take the smaller of the lower ends and the larger of the upper ends.
4. **nit**, <1>14 and <1>15, for the Lean prover. <1>14 is `Submodule.exists_re_inner_eq_ite` with n = 3, for which only the infinite dimension of $\TwoBr$ and <1>6 are needed. <1>15 and <1>16 are the private lemma `exists_not_commute_evenAlgebra` in `Results/Nets/MajoranaEvenNet.lean`, which is already stated for a general one-particle space.
5. **nit**, remark at the end. It says that <1>9 is needed also because the two components of a vector are approximated in different arcs. That is not a reason: <1>10 does without <1>9. Drop the first half of the sentence.

## Checked

**Statement.** I compared it with the Lean definitions in `Defs/CircleNet.lean`, not only with the database.
- *Fields of `CircleNet`.* `algebras` is an order homomorphism, which is <1>2. `locality` is for disjoint underlying sets, which is <1>3. `vacuum` and `vacuum_norm` are <1>1. There is no other field, so <1>4 is complete.
- *`IsHaagDual`* is `algebras I.compl = (algebras I).commutant`, which is <1>5 with the sides in the same order.
- *`HasCyclicSeparatingVacuum`* asks for both properties for every arc, which is <1>7 and <1>8.
- *`IsInnerContinuous`* asks for the equality of the algebra with the double centralizer of the union over the arcs compactly inside, which is <1>13.
- *Words.* Title, notes and remark claim no covariance, no energy, no strong additivity and no Ising conformal field theory. This is right: the even part is the one for the total parity, so products of one field of each branch are in the local algebras.

**Haag duality, <1>5.** The twist enters inside \mref{even-duality.duality}, and nowhere in this module. On F the commutant of the algebra of the fields of V is the twisted algebra of the fields of the real orthogonal complement. After restriction to the even part the twist is gone, and the verified output gives the commutant on H as the even algebra of the real orthogonal complement. Its hypotheses are a Fock representation, an even part, completeness of the one-particle space and a standard subspace, and all are given. \mref{two-branch-space.arc_compl} then turns the complement into the space of the complementary arc. The complementary arc is the interior of the complement, for all arcs of the circle including those that contain ∞, so no case is left out.

**Locality, <1>3.** J is open and disjoint from I, so it lies in the interior of the complement. Arcs that touch are covered. The orthogonality is in the order f in I, g in J that \mref{even-algebra-rules.commute} asks for.

**Cyclic and separating, <1>6 to <1>8.** The complex span contains the dense sum. The separating property uses <1>7 for the complementary arc, which is a proper arc, and locality for I and its complement, which are disjoint. It does not need duality.

**Inner continuity, <1>9 to <1>13.**
- <1>9 is true for two arbitrary arcs compactly inside I, disjoint or not. The point p is outside I, so I lies in one chart and is an interval there. K is compact because the closures are closed in the compact circle, and it lies in I by the definition. The strict inequalities a < m and M < b come from K ⊆ I. The arc J has a complement with interior points because it is contained in I. The closure of J lies in the image of a compact interval, which is closed because the circle is Hausdorff.
- <1>9 is needed in <1>12 only, where the two fields f, g of a generator must lie in the space of one arc. In <1>10 the two components may lie in different arcs, because the real span of W is enough. The proof uses it exactly so.
- <1>11 uses `mono` in the form with the closure of the real span. That is the verified hypothesis.
- <1>12 covers the adjoints, which \dref{even-algebra} includes.

**Elements that do not commute, <1>14 to <1>16.**
- The dimension count: two linear equations in three unknowns, and the inner product is linear in the second slot, so z is orthogonal to v₁ and v₂ and to their complex span. Correct also if v₁ and v₂ are zero or equal.
- jab = c(e)c(f)c(f)c(g)j = c(e)c(g)j and jba = c(f)c(g)c(e)c(f)j = c(g)c(e)j = -c(e)c(g)j. So the commutator is 2c(e)c(g) on the even part, of norm 2 on the vacuum.

**Numbers.** A finite model of the algebraic part: the Fock space of ℂ⁴ = ℂ² ⊕ ℂ², a random standard subspace K of ℂ², V = {(ā, b)} and the even part of dimension 8. The even algebra of V has dimension 8, its commutant has dimension 8 and coincides with the even algebra built from the complement of K in the same way. The vacuum is cyclic, and the algebra is not commutative.

`db.py check` reports nothing on this module. All inputs outside `two-branch-space` are verified. The verdict on `two-branch-space` is in its own review.
