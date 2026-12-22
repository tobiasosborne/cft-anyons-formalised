# Review 1 of ultralocal-two-interval
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (orchestrator). 2026-12-22.
Read at `897d45cb` (the branch moved from `5b86ba53` during the review; the difference is in notes only).

Verdict: ACCEPT

## Findings

1. **minor**, output `main`, statement. Its last sentence, "The net is not a conformal field theory", is not in the type, and it
   has no referent: the output is an existence statement, and on paper conformal nets satisfy it too (Virasoro, c = 1/2). The
   Lamport proof says itself that the sentence is not a claim. Repair: delete it from the statement in `module.toml` and
   `lamport.tex`, and with it the second sentence of ⟨1⟩5 ⟨2⟩QED. The notes and the docstring already say it of the ultralocal net.
2. **minor**, title. "Two-interval index one" names a value, and `finite-index` says "No value of an index is defined". The title
   also goes to `dag.md` without the caveat of the notes on "completely rational". Repair, for example: "The ultralocal net is a
   completely rational vacuum net, with two-interval duality". If "index one" stays in the note of
   `circle-net-finite-two-interval-index`, say there what it means: the inequality of `finite-index` holds with E = id and c = 1.
3. **nit**, inputs. `exponential-map`, `exponential-algebra`, `arc-projection`, `turn-space` and `turn-translation` are declared and
   never cited by `\dref`. The first four are used through their words or macros. Cite them at first use (⟨1⟩1, ⟨1⟩2 ⟨2⟩4, ⟨1⟩5 ⟨2⟩1).
   `turn-translation` is the hypothesis of `ultralocal-net-exists.rotations`; cite it in ⟨1⟩5 ⟨2⟩1.
4. **nit**, ⟨1⟩5 ⟨2⟩3. `split-arc-algebras.isometries` also needs the split property and separability. Name
   \mref{ultralocal-example.split} and ⟨2⟩1 there.
5. **nit**, ⟨1⟩5 ⟨2⟩2. "The conditions are ⟨2⟩1, ..." lists the inputs without saying which gives which clause. The order is that of
   (i) to (vi), so nothing is missing.
6. **nit**, notes of `completely-rational-vacuum-net`. "so does the ultralocal net" is meant with a rotation group and a heat that
   are chosen for it. Add "with a suitable heat", since that heat is not one of a Hamiltonian.

The notes in `db/definitions/finite-index.toml` say "In Lean" of this module. That is true only once it is `verified`, so they
should land together with it.

## Checked

**Statements against types and database.**
- The three statements in `module.toml` and `lamport.tex` are the same text, and the three types agree with the Lean file. The types
  of all 20 module inputs agree with the outputs they name (compared by script).
- Bounded arcs: `IsBounded` says that ∞ is not in the closure, and `IsBounded.eq_ofIoo` gives the image of (a,b), as in `bounded-arc`.
- Disjoint closures: closures in the circle, in `duality`, in `HasFiniteTwoIntervalIndex` and in the database. Closures of bounded
  arcs do not contain ∞, so this is disjointness of [a,b] and [c,d]. Arcs with a common end point are excluded in all three.
- Dual algebra: text and Lean both take the bounded arcs K disjoint from I and from J, with no closure on K. Arcs next to ∞ enter
  only as bounded arcs (d,t) and (s,a), for all t and s. An arc through ∞ is not in the family. The proof does not need it:
  `line-interval-duality.line_dual` is stated with the same family.
- `HasFiniteIndex N M` has N the algebra of the two arcs and M the dual algebra, as in the database.
- `main`: the clauses (i) to (vi) of `completely-rational-vacuum-net` are the fields of the structure.

**Honesty of the notes.**
- Module notes, sentence by sentence: true. The vacuum is not cyclic for A(I), because A(I)e(0) spans the Fock space of the functions
  on I, tensored with one vector. "Outside dimension one, with non-commutative arc algebras" is what `main` proves. The limit, that
  neither the growth of the index nor a nontrivial expectation is tested, is right. So is the last sentence: x ∈ A((a,d)) uses only
  Haag duality, strong additivity and inner continuity.
- The docstrings of the Lean file, of `CompletelyRationalNet.lean` and the two changed database notes say that the net is not a
  conformal field theory. None presents it as evidence for the uniform inverse theorem.
- The headline module `uniform-inverse-completely-rational` is no longer changed on this branch. Its note calls the trivial net the
  only net in Lean known to satisfy the hypotheses. This stays true: its output `clauses` also asks Möbius covariance and that the
  heat gives the dynamics, which nobody has shown for the ultralocal net.

**Proof, step by step.**
- ⟨1⟩1: `diff_singleton` gives a sum minus a product, and `disjoint` removes the product.
- ⟨1⟩2 ⟨2⟩1: the hypotheses of `line_dual` are Haag duality, strong additivity and inner continuity; the last needs a rotation group,
  which is supplied. x commutes with a generating set that is closed under adjoints, hence with A((a,d))′, and A((a,d))″ = A((a,d)).
- ⟨1⟩2 ⟨2⟩3, ⟨2⟩4: P_ad = P_ab + P_bc + P_cd, so 1−Q = (1−P_ad) + P_bc, and (1−P_ad)P_bc = P_bc − P_bc = 0. These are the
  hypotheses of `add`. The commutant of A((a,d)) is the algebra of 1−P_ad.
- ⟨1⟩2 QED: x lies in the commutant of the algebra of 1−Q, which is the bicommutant of the algebra of Q. `add` for P_ab P_cd = 0
  gives the algebra of the two arcs.
- ⟨1⟩3: if c ≤ b and a ≤ d, then max(a,c) lies in [a,b] and in [c,d]. So b < c or d < a, and the second case is the first with the
  arcs exchanged.
- ⟨1⟩4: for N = M the identity has every property of `normal-expectation`, and c = 1.
- ⟨1⟩5: ⟨sₘΩ, sₙΩ⟩ = ⟨Ω, sₘ*sₙΩ⟩ = δ for the unit vector Ω. Two operators that do not commute are not scalars, so the hypothesis of
  `isometries` holds. The space from `exists` for K = L²(ℝ/ℤ) lies in `Type`, as the output says.
- Every declared module input is cited, and none that is used is missing. The Lean file imports the same ten modules. No cycle:
  `scripts/db.py check` passes.

Not done: no build. I read the Lean file only to compare statements, imports and the route of the proof.
