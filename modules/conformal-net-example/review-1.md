# Review 1 of conformal-net-example
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

The statement is true, the four steps and the QED are correct, and the five properties are exactly the hypotheses on a net in conformal-net-hypotheses.uniform. No blocker, major or minor.

## Findings
1. **nit**, steps <1>2 and <1>3: "strongly additive", "the split property" and "a heat for ω" are used without a reference to circle-net-strongly-additive, split-property and net-dynamics. They are clauses
   of completely-rational-vacuum-net and completely-rational-mobius-net, which are cited, so nothing is missing in the argument.
2. **nit**, for the Lean prover: <1>2 needs no choice of arcs. `CircleNet.HasFiniteTwoIntervalIndex.hasFiniteIndexPair` in Defs/CompletelyRationalMobiusNet.lean is this step, with the same arcs (0,1) and (2,3).
3. **nit**, input `hypotheses`: the proof uses nothing of conformal-net-hypotheses.uniform; the statement only names it. The Lean theorem does not need the import. That its conclusion fits the hypotheses of
   `uniformInverse_conformalNet` is then checked by reading only, unless the file applies that theorem once.

## Checked
**The five properties, Lean type against Lean type.** The hypotheses on `A` in `uniformInverse_conformalNet` are, in this order, `A.HasUniqueVacuum`, `A.IsDiffeomorphismCovariant`, `A.IsCompletelyRational`,
`HasTraceClassRotationHeat A.U`, `A.toCircleNet.IsHaagDual`. The output has the same five terms in the same order, for the same `A`, and no other condition on a net occurs there. `H : Type u` here fits
`H : Type w` there.

**Text and type.** The text of the interface and of lamport.tex is the same. Clause by clause it says what the type says: the algebras for every proper arc, `j A.vacuum = Ω`, the five properties. The one universe
for F and H is that of the input. The hypotheses can be met: a Fock representation exists (fock-representation-exists.exists) and has an even part. The output drops X and the clause on the operators W, and claims neither.

**Inputs.** All three modules are verified. The types in the interface are those of their own interfaces (compared by script). I read them against the Lean sources too; for trace_class part of the binders is in the
`variable` lines of the file. The references in lamport.tex and the declared definitions are the same set.

**Steps.**
- <1>1 is the input without the clause on W.
- <1>2: the fields `additive` and `split` of `IsCompletelyRationalVacuumNet` are those of `IsCompletelyRational`. The field `index` is for all pairs of bounded arcs with disjoint closures; [0,1] and [2,3] are disjoint.
- <1>3: the field `dynamics` is `NetDynamics A.vacuum R X` with R(x) = U(R(2πx)), and `trace_class` allows any R and any Ω. (c) is its second hypothesis, for the same U.
- <1>4 is the field `haag`, for the same net `A.toCircleNet`.
- QED: all properties are of the one net of <1>1.

**Notes.** They claim nothing beyond the statement and verified modules. The arc algebras are not commutative by majorana-even-net.noncommutative. The only earlier instance in Lean is the trivial net. The lattice clauses are
majorana-completely-rational.realised, for a net with the same algebras and vacuum. No claim is made on sectors or on a Virasoro net.

Not checked: I did not elaborate the type, because the task excludes lake.
