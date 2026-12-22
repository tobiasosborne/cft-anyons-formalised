# Review 1 of circle-net-consequences
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

Both outputs are proved in Lean in `scratch/review-cnc/Cnc.lean` (112 lines, axioms `propext`, `Classical.choice`,
`Quot.sound` only), with the names and hypotheses of the interface. `scratch/` is not tracked by git; the Lean prover should
take the file over.

## Findings
1. **minor**, step <1>2 (and the choice of two arcs in <1>6), interface: the step uses that every proper arc is the image of an
   interval `(α,β)` with `α<β<α+1`, that a rotation by `x` turns shifts it, and that its closure is the image of the closed interval. The
   first is the output `arc-lifts.exists_turn_arc` (verified), the rest are rules of the definition `turn-arc`. Neither is a declared input,
   nor in what the declared definitions use. Repair: add the module input `arc-lifts.exists_turn_arc` and the definition
   `turn-arc`, and cite them in <1>2 and <1>6. Without the first the Lean file may not import `CftAnyons.Results.Nets.ArcLifts`.
   `arc-lifts` has only definitions as inputs, so no cycle arises.
2. **nit**, step <1>6: `Z⊗1 = W Z W*` uses the split identity once with `(a,b)=(Z,1)` and once with `(1,Z)`. Say so.

## Checked
- **Statements.** Read against `CircleNet.lean` and `TwoCopyTransition.lean`. Text and type agree. No hypothesis is missing: `inner` does not
  use the vacuum, the period or locality, `irreducible` uses of the vacuum only that it has norm one (so `H ≠ 0`).
- **Arcs through ∞.** `IsStronglyAdditive` quantifies over every `p : OnePoint ℝ` in the arc. The proof works in turns, where ∞ is the
  point at 1/2, so an arc through ∞, or with `p = ∞`, needs no separate case. The Lean proof makes none.
- **Degenerate arcs.** A `ProperArc` has a complement with nonempty interior, so the circle without a point is not a proper arc and
  `β<α+1` is strict. Both halves are again proper arcs.
- **Rotations.** `R x` acts by `mobiusRot (2πx)`, which adds `x` turns. The left half `(α,γ)` goes forwards and the right half `(γ,β)`
  backwards, away from the outer end points. `δ=(β-α)/2` is right for both; the closed arcs `[α+x,γ+x]` and `[γ-x,β-x]` lie in `(α,β)` for `0<x<δ`.
- **Strong limits.** The estimate in <1>3 is right, and only `R(±x)→1` strongly is used. The limit commutes with every member of the commutant.
- **Complement of a complement.** `ProperArc.compl_compl` holds for every proper arc, so <1>5 is right with duality applied to `I'`.
- **Irreducibility.** A two-dimensional test: the constant diagonal net on `ℂ²` is Haag dual and reducible, and it is not spatially split
  (example in `TwoCopyTransition.lean`), so the split hypothesis is needed.
