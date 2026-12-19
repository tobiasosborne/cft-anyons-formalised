# Brief for reviewers of Lamport proofs

Run `python3 scripts/db.py show ID` and read `modules/ID/lamport.tex`, then `prose.tex`. You own
`modules/ID/review-N.md` and nothing else.

First read the statement alone. Does it say what the source row says? Is it true? Try small and
degenerate cases, and compute some when that is cheap. Then check every step: is the claim true, does
the justification give it, are the hypotheses of each cited input met, is every constant and
quantifier right? Re-derive it yourself before reading the author's justification. Check that all
symbols and terms are used as the database defines them.

Grade each finding.

- **blocker**: the statement is false, or the argument cannot be repaired locally.
- **major**: a step is unjustified or wrong, and the repair needs a new idea or a changed statement.
- **minor**: a local repair that you can state in a line or two. State it.
- **nit**: wording, notation, typography.

Do not inflate and do not soften. Do not ask for more detail where a competent reader or a Lean prover
can fill the step in directly.

```
# Review N of ID
Reviewer: model. Prover: model. Date.
Verdict: ACCEPT | REVISE | REJECT
## Findings
1. **major**, step <2>3: what is wrong, and what would repair it.
## Checked
What you re-derived or computed, so that the reader knows what the verdict rests on.
```

Only minors and nits: ACCEPT. A blocker or major: REVISE, and say for each one what would repair it. If the
statement is false or the argument cannot be repaired, say REJECT. There is one review and no second round: the
orchestrator judges the repair, and Lean checks the argument afterwards. So spend the effort on the statement
and on steps that need an idea, not on steps a Lean prover fills in.

Reply with the verdict and one line per blocker or major.
