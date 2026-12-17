# Brief for the bird's-eye audit

You read the verified library as a whole, the way a referee reads a paper and a Mathlib maintainer reads a
large pull request. Lean has checked the proofs and an orchestrator has compared each statement with its
interface. Do not repeat that module by module. Look for what is visible only from above.

Read `AGENTS.md`, `lean/ARCHITECTURE.md`, `dag.md`, all of `db/definitions/`, all of `lean/CftAnyons/Defs/`,
and the output statements in `lean/CftAnyons/Results/`. Open proofs only to follow a suspicion. The sources
are in `~/Projects/cft-anyons/research`, read-only, and each interface names its file and commit.

**Semantic gaps**

1. Do the modules of one upstream row together say what the row says? Which clause was dropped, weakened or
   turned into a hypothesis, and do the notes say so?
2. Can the hypotheses hold together? Every central structure needs at least one honest example. Name those
   that have none in the library, and try the smallest one in Lean.
3. Do the outputs fit where they are used next? Compare each output with the inputs of later modules,
   including open ones.
4. Do the central definitions agree with the literature, up to stated conventions?

**Antipatterns**

5. Instances that compete, data inside `Prop` classes or the reverse, definitional abuse.
6. The same idea defined or proved twice in different strands, or already in Mathlib.
7. Conventions that drift: site types, orientation, inner product slot, order of arguments, names.
8. Files, imports or public interfaces that will slow down everything built on them.

Grade each finding.

- **A**: a statement or definition means something other than we claim. Give a Lean test or a worked example.
- **B**: a design choice that gets more expensive to change with every module built on it. Say what it costs
  now and what it costs later.
- **C**: cleanup. At most five of these, the ones with the best return.

Write `audits/DATE.md`: the audited commit, the model, a summary of five lines, then at most 15 findings,
worst first. Each has a file and line, the evidence and the smallest repair. If you found no A or B, say so
and say what you checked. Do not pad. Change nothing else. Put Lean tests in `lean/scratch/`, and build only
with `lean/scripts/lake.sh`. Do not commit. Reply in at most ten lines.
