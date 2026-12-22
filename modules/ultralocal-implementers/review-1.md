# Review 1 of ultralocal-implementers

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (orchestrator). Date: 2026-12-22.

Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, hint for ⟨1⟩2 and ⟨1⟩6: in `exponential-vectors.unitary` the space `X` is quantified inside the existential, in a fixed universe. Take that output with `X : Type`. The sets `S ⊆ (Fin n → ℝ)` of `IsProjectivelyContinuous` are all in `Type`, so one `Γ` serves for all of them.
2. **nit**, hint for ⟨1⟩4: `expAlgebra` is defined with `StarSubalgebra.centralizer`, which centralises the generators and their adjoints. So ⟨2⟩2 and ⟨2⟩3 are its two membership conditions, and ⟨2⟩4 is one more centraliser.

## Checked

**Statement against the type and the database.** The type is the text. The conclusion has the form of the field `implementers` of `IsRationalVacuumNet`, with one `U` for both properties. It elaborates in the worktree.

**(D1).** `exponential-algebra-rules.conj` applies with `u(g)` and `U(g)`. Its hypothesis is `U(g)e(h) = e(u(g)h)`. The result is `ExpAlg e (u(g) P_I u(g)*) = ExpAlg e P_{gI}`, equality of sets as the field `covariant` asks.

**(D2).** The hypothesis of the second property of `diffeo-unitaries.exists` is word for word that of the field `local_mem`. `uP' = P'` gives `u*P' = P'` and `P'u = P'`.
For a generator `T` of `ExpAlg e P'` I computed `U T e(h) = exp⟪k,h⟫ e(f + uh - P'h)` and `T U e(h) = exp⟪k,uh⟫ e(f + uh - P'uh)`. They agree because `P'uh = P'h` and `⟪k,uh⟫ = ⟪k,h⟫`.
Haag duality in the form `(ExpAlg e P')' = ExpAlg e (1 - P')` is used for `P'`, and `1 - P' = P_I`. So the operator lands in the algebra of `I`, not of the complement. The case `g = 1`, with no moved points, gives `U = 1`.

**(D3).** `Γ` and `u` are homomorphisms, the product in the group is composition, so `z = 1`.

**Continuity.** The hypotheses on `S`, `F`, `h` in `IsProjectivelyContinuous` and in the third property of `u` are the same, with `ContDiffAt` at the points of `S × ℝ`. Strong continuity on `S` gives more than is asked.

**Inputs.** All citations are declared, no module input is unused, the types agree with the outputs. I took `diffeo-unitaries` as given.

**Title and notes.** No overclaim. The notes say that the net is not a conformal field theory.
