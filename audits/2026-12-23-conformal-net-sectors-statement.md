# The statement of `conformal-net-sectors.main`

Reader: Claude Opus 5.6, 2026-12-23, without the author's context. Only the statement was read; there is no proof to review.
Read: the interface, `scratch/law/G1/Sectors.lean`, the definitions named in the task and those below them, the interfaces of the two inputs,
`audits/2026-12-23-theorem-t-statement.md`, `audits/2026-12-23-known-rational-nets.md`, the truths named below, and in the PDFs KLM pp. 10–11 and 24–28 and Guido–Longo pp. 12 and 17.

## Verdict: ACCEPT WITH CHANGES

**The Lean type is right and needs no change.** No blocker, no major. Six minor findings and four nits, all in the title, the statement text and the notes.
The first is the important one: the rotations of a sector are free up to a character, so "matched by twist" does not mean what a specialist will read.

The module is `open`, and both inputs (`fields`, `chiral`) are `accepted`, not `verified`. Nothing here says that the theorem is proved.

## Findings

### Minor

**1. The rotations and the spin are not those of the sector.** Statement, first two sentences; notes, (3).
"Its irreducible sectors, each with its rotations" and "matched by twist" suggest the canonical rotations, which come from the Möbius covariance of the sector, and the twist e^{2πih}.
The hypotheses ask only for *some* one-parameter group that implements the rotations. If U implements them, so does x ↦ e^{2πicx}U(x), and by irreducibility there is no other freedom. With X replaced by e^{−c}X, c ≥ 0, all hypotheses survive
(`CircleNet.IsCovariantSector.shift`, `strip_shift`), and the spin s becomes s + c. So one sector meets the matching with **every** simple puncture that is not the unit.
A net with no sector but the vacuum satisfies the hypotheses with a non-empty list (answer 2). The text of `chiral` says this; the statement here points to that text but does not repeat it, and its short form alone misleads.

*Replace the first two sentences of the statement by:*
> Take a completely rational and Haag dual local conformal net with trace-class heat and a finite list of its irreducible sectors. Let each sector be given with a one-parameter group that implements the rotations and whose generator is nonnegative and has trace-class heat. This group is supplied, and it is fixed by the sector only up to a character $x\mapsto\ee^{2\pi\ii cx}$. If the full turns of these groups are the twists of simple, pairwise non-isomorphic punctures of $\cat$ other than the unit, then for every $\ell<1$ the list together with the vacuum is lattice realised at these punctures, with equality of the interval algebras for arcs shorter than $\ell$ turns and in a model that may depend on $\ell$, on the object of every unit site that is a generating site.

(This text also settles findings 2 and 3.)

*Replace the last sentence of the statement, from "a sector is tied", by:*
> a sector is tied to its puncture only by the full turn of the supplied rotations, which need not be $\ee^{2\pi\ii h}$ with the conformal weight $h$ of the sector: the vacuum representation with shifted energies matches every simple puncture. Only covariance under rotations is asked. The energies are put into the Hamiltonians and not derived from $\cat$, and nothing is said on fusion, on braiding or on an identification of the sectors of $A$ with $Z(\cat)$.

*Add to (3) of the notes:*
> The corollary gives one such U, the restriction of the representation of the covering group of the Möbius group. The hypothesis admits every U that differs from it by a character, so s need not be the conformal weight modulo one.

**2. The bound ℓ is missing.** Title and statement. "One lattice limit" and "is lattice realised at these punctures" read as one model for all arcs, which is on the list of forbidden sentences.
The word ℓ occurs only below `\dref{sectors-realised}`. *Statement:* see finding 1. *Title, replace by:*
> Finitely many sectors of a conformal net in the usual definition at punctures with matching twists

**3. "On every generating site" is more than the theorem.** A generating site is any object whose powers contain every object (`\dref{generating-site}`). The theorem needs a *unit site*: a unitary half-braiding, a central vacancy and two unit copies. The detailed text is right, the first paragraph is not. *Repair:* see finding 1.

**4. Note (5) omits conditions.** The vacuum is a member of the longer list and sits at the unit puncture. So a list that contains the vacuum is not matched by the argument of §6, and neither are arbitrary rotations.
§6 also marks its step 4, the comparison with the inverse twist of the library, as the author's own unreviewed computation. *Replace the sentence "That the category … not part of this module." by:*
> For the category of the sectors of A itself, §6 of the audit argues on paper that such a matching exists for a list of pairwise inequivalent irreducible sectors, none of them equivalent to the vacuum, each with its canonical rotations. The vacuum is not listed because the theorem adds it at the unit. One step, the comparison with the inverse twist of the library, is an unreviewed computation. None of this is part of the module.

*And write (5) in full:*
> (5) The matching: the ζ_i are simple, not zero, pairwise without morphisms between them and without morphisms to or from the unit, and the twist of ζ_i is e^{2πi s_i}.

**5. Note (4) claims too much for vertex algebras, and leaves out what is known on positivity.** "Known where the sectors are identified with modules of a vertex algebra" lacks the condition under which the characters converge.
§4 and §6 of the audit have it: a C₂-cofinite algebra (G10), with the identification of G9b or G9c. And L₀ ≥ 0 for the canonical rotations *is* a theorem, the same Cor. 40. *Replace the last sentence of (4) by:*
> For the canonical rotations of a sector of a completely rational net L₀ ≥ 0 is part of Cor. 40. The finite trace in a charged sector follows from no theorem that we found (§4 and §6 of that audit). It is known where the sectors are identified with the modules of a C₂-cofinite vertex operator algebra, as for the families in G9b and G9c there.

**6. The status of the literature is not said.** Only `type-iii-normal-representation-equivalence` is blessed. Cor. 40 of KLM is in the entry `klm-sectors-modular-category`, and spin and statistics in `conformal-spin-statistics`; both are `candidate`. No proof uses them, so the rule on candidates is kept, but the notes read as if all were settled. *Add to the notes:*
> The two entries behind (3) and (5), klm-sectors-modular-category and conformal-spin-statistics, are candidates. They are remarks here and no input.

### Nits

- **7.** Note (1), "automatic for factors of type III". The truth also needs that the arc algebras are such factors, and separable spaces. Add: "The arc algebras are type III₁ factors unless the net is trivial (blessed, mobius-net-modular-structure), and H and K are separable by the trace-class heats."
- **8.** Notes: `chiral` says that its proof does not use U(x) = X^{-2πix}. Say it here too: "The relation of U and X says which dynamics is realised; the proof does not use it." Also: "X U(x) = U(x) X, the last field of covariant-sector, follows from it."
- **9.** Notes, "the reading of L94 §1". The sectors come from L68, the row of `uniform-inverse-sectors`. Add "and of L68 for the sectors".
- **10.** The inputs `completely-rational-vacuum-net`, `net-mobius-rotation` and `sectors-with-vacuum` are not cited in the statement. They occur in the types, so they may stay.

## Answers

### 1. Does the type say what the statement says? Yes

| Point | Result |
|---|---|
| Order | 𝒞, site; then D′ and the solution; then H, A and the five hypotheses; then X₀; then ι, S, ζ; ℓ only inside `SectorsRealised`. As in the text |
| X₀ | Depends on A only, and is unique: the weight spaces n ≥ 0 are total. So "∃ X₀" hides no choice, and "that is e^{−L₀}" is right |
| Universes | H and all K_i in `Type w`, ι in a universe of its own. D′ is chosen after the universes. No restriction in practice, since all spaces are separable (nit 5 of the audit of T) |
| Implicit arguments | H and ι are implicit, A, S and ζ explicit. The pairing P and its standardness are used as local instances, so `SectorsRealised` is about the P of the theorem |
| Spin of the vacuum | `o.elim 0 …`, the spin in `SectorData.vacuum`. The entry `none` of the matching is a theorem (`IsTwistMatching.option`) and no hidden hypothesis |
| Factor 2π | `Rot x = U(mobiusRot (2πx))`, U_i(x) = `stripUnitary X_i (2πx)`, arcs moved by `mobiusRot (2πx)`, full turn at x = 1. Consistent. X₀ has angle t in radians without the factor, also right |
| Sign | `stripUnitary X t` is X^{−it} = e^{itL₀} for X = e^{−L₀}. The "X^{-2πix}" of the notes is right |

Compared by a script, up to white space: the types of `fields` and `chiral` in the interface equal the outputs they name, and the type of `main` equals the text in `Sectors.lean`.
That file elaborates; the five `sorry` are in input statements, none in `main`.

### 2. Can the hypotheses hold together? Yes, also with a non-empty list

- **Lean**, `scratch/reader-g1b/Hyp.lean`, `all_hyps` (axioms `propext`, `Classical.choice`, `Quot.sound`; not tracked): **all** hypotheses hold at once for the trivial net, 𝒞 = Hilbert spaces graded by {1, −1}, and a list of one member of spin 1/2 mod 1 at the puncture of twist −1. The member is the vacuum with shifted energies.
- **Not degenerate.** For the even part of the free fermion with its odd part the audit of T has all hypotheses of `chiral` in Lean. For `main` one needs in addition its diffeomorphism covariance and its trace-class heat in the form used here. I did not check these.
- **No conflict.** U(x) = X^{−2πix} with U(1) = e^{2πis} says that the energies lie in s + ℤ, as they should. The matching at the unit asks e^0 · 1 = 1.
- **Limits of the list** (paper). If 𝒞 is the category of Hilbert spaces, its centre has only the unit as simple object, and only the empty list is allowed.

Redundant, all harmless:

| Hypothesis | Follows from |
|---|---|
| U additive and continuous, U commutes with X | U(x) = X^{−2πix} |
| U(1) is a scalar | covariance and irreducibility; the clause only names s modulo one |
| equivalence to the vacuum on every arc | type III and separability, on paper |
| Haag duality; split; strong additivity | Möbius covariance with unique vacuum; diffeomorphism covariance; split and finite index. On paper, all blessed |
| X, as a datum | U determines it, by U(x) = X^{−2πix} for all x |

### 3. The five sector conditions

All five are in the hypotheses, and together they are **complete**. Against the fields of `IsCovariantSector`:

| Note | Fields | Literature as claimed? |
|---|---|---|
| (1) | `nontrivial`, `family`, `localisable` | yes, blessed; nit 7 |
| (2) | `irreducible` | nothing claimed |
| (3) | `map_add`, `continuous`, `turn`, `covariant` | yes for the existence of such a U: Cor. 40 is on p. 27 with these words, for separable spaces. Not for the given U, finding 1. `candidate`, finding 6 |
| (4) | `nonneg`, `le_one`, `injective`, `extendedTraceNorm_rpow_ne_top`, `rotation_comp`, and the separate hypothesis on U and X | the gap on the trace is stated correctly; the last clause is too wide, finding 5 |
| (5) | `IsTwistMatching` | two conditions missing, finding 4 |

### 4. Sentences that claim more than the theorem

- Title, "as one lattice limit", and the first paragraph without ℓ: "one model for all arcs" (finding 2).
- "On every generating site" (finding 3).
- "Its rotations", "matched by twist": not on the list, but in the spirit of "ζ_s is the DHR label of S_s" (finding 1).
- The other forbidden sentences do not occur. The disclaimers on energies, fusion, braiding and Z(𝒞) are there. "Möbius covariant sectors" is not said, but it should be denied; the text in finding 1 does so.

I would add to the list of sentences that may not be used of this module: "the conformal weights of the sectors", "the twist of the sector" without "of the supplied rotations", and "𝒞 is the category of sectors of A".

### 5. Would a specialist accept the words?

**"Completely rational conformal net": yes.** Kawahigashi–Longo's axioms, KLM's Definition 8, with finite index for one pair of arcs. Trace-class heat is an extra hypothesis and is named as one.

**"Irreducible sectors": yes for π.** A compatible family of normal representations, equivalent to the vacuum on every arc and irreducible, is an irreducible DHR representation; KLM, p. 27, say that on the circle these are just the locally normal ones.
They would say "representation" where we have a representation and "sector" for its class. A list here may contain equivalent members.

**In this order they would object:**
1. *The rotations are not the canonical ones.* The twist is an invariant of the sector, e^{2πih}, and here it can be moved to any value. This is finding 1.
2. *The matching is empty as a condition on 𝒞.* It does not see Rep(A), fusion or braiding. The statement says so.
3. *Trace class in the charged sectors is assumed.* Rightly said to be open in general.
4. *Haag duality, split and strong additivity need not be assumed.* The notes of `conformal-net-hypotheses` say so.

## Not checked

The proofs of the inputs, the lattice clauses below `HasSectorClauses` beyond their types and docstrings (I rely on the audit of T), and the locators of the audit of known nets other than KLM Theorem 33 and Cor. 40, Guido–Longo Theorems 2.11 and 3.13, Henriques–Tener Theorem 4.1 and Gaberdiel–Neitzke eq. (44), which are right.

## Orchestrator, 2026-12-23: what was done, and what a definition with canonical rotations would need

All ten findings are entered in the interface. The advisor approved type and text the same day.

A later definition that fixes the rotations and the spin needs three things.
1. A strongly continuous unitary representation of the universal covering group of PSL(2,ℝ) on K that implements the Möbius covariance of the net on every proper arc, in place of the one-parameter group U. The library has no covering group; it could be the group of pairs of an element of PSL(2,ℝ) and a lift of its action to the real line.
2. The lemma that this representation is unique for an irreducible π: two of them differ by a character, and the covering group is perfect, so it has no nontrivial character. Then U(x), the lift of the rotation by x turns, and s modulo one are fixed by π.
3. Existence for the sectors of a completely rational net, Cor. 40 of KLM, as a blessed truth. The matching by twist would then speak of e^{2πih}, by `conformal-spin-statistics`. Both entries are candidates today.
