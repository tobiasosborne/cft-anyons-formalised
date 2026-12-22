# Review 1 of uniform-inverse-completely-rational

Reviewer: Claude Opus 5.6 (independent, without the prover's context). Prover: Claude Opus 5.6 (xhigh). 2026-12-22.

Verdict: ACCEPT

No blocker, no major. The Lean types and the proof are right. Finding 1 is a false sentence in the interface and has to be corrected before
`db.py accept`, because the statement is locked there.

## Findings

1. **minor**, statement of `clauses`, and the docstring of `IsCompletelyRationalVacuumNet`. "No hypothesis is the conclusion of a theorem on nets"
   and "no field is the conclusion of a theorem on nets" are false. In the chiral case, by blessed truths of this repository:
   - Haag duality is a theorem for irreducible Möbius covariant nets with positive energy (`mobius-net-modular-structure`);
   - the split property follows from the trace-class heat (`trace-class-implies-split`), as the `notes` of this module say themselves;
   - if the implementers extend the Möbius representation, which the structure does not ask, split follows from them too
     (`conformal-net-automatic-split`), and strong additivity follows from split and finite index (`split-net-finite-uncountable-dichotomy`).

   What is true, and what is meant: every hypothesis on the net is one that L94 §1 makes. I compared them one by one, see below.
   Repair, in `module.toml`, `lamport.tex` and `lean/CftAnyons/Defs/CompletelyRationalNet.lean`: "Every hypothesis on the supplied net is a
   hypothesis of L94 §1. They are not independent: in the chiral case Haag duality and the split property follow from the others by theorems of
   the literature, which are not used here."
2. **nit**, docstring of `IsCompletelyRationalVacuumNet`. It drops a caveat that `IsRationalVacuumNet` has: the field `dynamics` ties the heat to the
   vacuum and to `Rot`, not to the algebras; only the chiral and the full clause make it the heat of the net. "Satisfies the hypotheses of L94 on
   the supplied net" is therefore more than the structure says. It also has no positive energy, no Möbius covariance and no identification of the
   sectors. Copy the sentence and write "the interval, covariance and heat hypotheses". The header of the file lists split, strong additivity and
   finite index as complete rationality; Haag duality belongs to the list.
3. **nit**, statement of `clauses`. The limits of the theorem come in only by reference to `uniform-inverse.clauses`. The headline is
   the text that people read alone, and `audits/2026-12-22-star-statement.md` had its one major finding on this point. Repeat the two sentences here
   and in the Lean docstring: "The theorem selects no interaction from 𝒞 and says nothing on the locality of the dynamics" and "Only the site and its
   dual are chosen before the net".
4. **nit**, inputs. `circle-net-spatial-split`, `circle-net-local-rigidity`, `circle-net-inner-continuous`, `cyclic-vector-code` and
   `lattice-realisation` occur in no output and no step. Drop them.
5. **nit**, for the advisor, once both modules are verified. Then these texts are out of date: the docstring of `IsRationalVacuumNet` on `rigid` ("uses the
   positive-energy structure of the source and is on paper only"), the `notes` of `rational-vacuum-net` ("known only on paper"), and the
   sentences on charge cancellation in `uniform-inverse`. The last is an accepted module.

## Checked

**`clauses`, Lean against Lean.** By script: the type is that of `uniform-inverse.clauses` with `IsRationalVacuumNet` replaced by
`IsCompletelyRationalVacuumNet` in both places, and nothing else. Same universes `u`, `v`, `w`; same order: `D'`, the pairing and its standardness come
before every net, and one choice serves the chiral and the full clause. The result is not stronger than what is proved, since the new hypothesis
implies the old one for the same `A`, `Rot`, `X`.

**`clauses`, TeX against Lean.** From "Let 𝒞 be" on, the TeX is that of `uniform-inverse.clauses` with "completely" inserted twice and one reference
dropped (by script). Read against the type: `R(x) = U(rot 2πx)` in the chiral clause; `Rot` is arbitrary in the full one, which the text says; the
heat is tied to the net by `stripUnitary` in both; the double-cone formula has the same index set. No hypothesis of the type is missing from the text.

**`rational`.** TeX and type agree. The type has no separability assumption. It is not hidden: `heat-separability.of_dynamics` gives it from the field
`dynamics`, and `rigidity-from-finite-index.main` needs it as an instance. Its other five hypotheses are the fields `index`, `rotation`, `haag`,
`additive` and `split`. The proof is complete.

**Definition.** The seven fields are those of `IsRationalVacuumNet` with `index` for `rigid`, in Lean and in the database. The index condition is (d) of
Kawahigashi, Longo and Müger: bounded pairs with disjoint closures, dual algebra from the bounded arcs. The minimal index and the bound by some expectation agree in
the irreducible case. In the full case the net is the time-zero net, and database, docstring and remark say so.

**Against L94 §1** (`a19ec78`, with L38 §1).

| L94 | here |
|---|---|
| Haag duality, strong additivity, split, finite two-interval index | fields |
| genuine rotations of period one turn fixing Ω | field |
| local diffeomorphism implementers, strongly continuous projective covariance | field, with the part of the continuity that is used |
| D ≥ 0, ker D = ℂΩ, trace-class heat, D commutes with the rotations | field `dynamics`, tied to the net in the two clauses |
| Möbius covariance, positive energy, time translations | `LocalMobiusNet`, `CylinderNet` and the two covariance hypotheses |
| type III, cyclic separating vacuum, inner continuity, separability, nontrivial net, light translations, sectors ≅ Z(𝒞) | not asked, so the theorem is more general; the text says that the sectors are not part of it |

So the statement assumes nothing that L94 does not. The difference that remained in the star, charge cancellation, is gone.

**Degenerate cases.** The trivial net satisfies the structure in Lean, and the docstring says so. The constant diagonal net on ℂ² is excluded by `split`.
