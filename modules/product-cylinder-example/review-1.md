# Review 1 of product-cylinder-example
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

There is no upstream row. The statements were judged on their own.

## Findings
None of any grade.

## Checked
- **`example`.** The three clauses of part (full) of `uniform-inverse-completely-rational.clauses` are `product-cylinder-net.hypotheses` with $A$ in both places. The $R(x)$ are
  unitaries as tensor products of unitaries.
- **No algebra is commutative.** $a,b\in A(\LeftArc{O})$ with $ab\ne ba$ give $a\otimes1,b\otimes1\in B(O)$, and the vacuum of the second factor, of norm one, separates
  $(ab-ba)\otimes1$ from zero.
- **The clause on the arcs.** `product-cylinder-net.arcs` with both nets equal to $A$. Its hypothesis, that no arc algebra is commutative, is the last clause of
  `majorana-completely-rational.example`. A chiral net viewed on the cylinder does not satisfy this clause, since its algebras do not depend on the right arc. So the notes are right that it
  separates the two.
- **`realised`, order of the choices.** $A$, $X$, $B$ and $R$ come from $(c,\Omega)$ and $j$ alone, before the category. In the Lean type the category and the unit site are quantified
  inside the existential for the net, which is what the last sentence of the statement says. $D'$ and the solution depend on the unit site only, as in the input.
- **Not more than the proof gives.** The statement takes the first conclusion of part (full), the lattice clauses, for the time-zero net with $R$ and $X\otimes X$. The second conclusion is
  mentioned as not stated. Nothing relates the category to the net.
- **Words.** The title, notes, remark, prose and Lean docstrings say tensor product of two chiral halves, not the diagonal (modular invariant) theory, not the critical Ising model, not the
  local fermion theory, nothing on sectors. This is accurate: the algebras are $A(\LeftArc{O})\bar\otimes A(\RightArc{O})$ with no further fields.
- The Lean types agree with both statements. Every cited definition and input is declared and used.

The two clauses that the inputs `majorana-completely-rational.net` and `.example` will gain were known beforehand and do not affect the argument. The verdict takes the statements of
`product-cylinder-net`, still `draft` when this was read, as given.
