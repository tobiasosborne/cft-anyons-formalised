# Review 1 of multiplet-sectors-realised
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 7bc2b443.
Verdict: ACCEPT
## Findings
1. **minor**, step ⟨1⟩14: `example` says more on intertwiners than (d) of `realised`. Its type is for all ordered pairs o ≠ o', so it contains the operators K₁ → K_{2,σ}. (d) and ⟨1⟩10 have only K_{2,σ} → K₁. Repair: add to ⟨1⟩14 that for T: K₁ → K_{2,σ} the adjoint intertwines in the other direction, by the argument of ⟨1⟩10⟨2⟩5, and is zero by (d).
2. **minor**, output `example`: the text says "a unit site u of power 1", the type does not contain it. Add `u.power = 1 ∧` before `IsGeneratingSite` in the type. The proof gives it, because `realised` has it.
3. **nit**, `example`, "or one of them with the vacuum representation": the type has only the direction from the sector to the vacuum. Write "or maps from one of them to the vacuum representation and intertwines". The other direction is its adjoint.
4. **nit**, (c) of `realised`: I is not introduced, and "cut at one turn" can be read as "at some turn". Write "for every proper arc I" and "cut at any one turn a, the same for all of them, whose point is not in I", as in the type and in ⟨1⟩8.
5. **nit**, ⟨1⟩14 in Lean: with ι = Fin n the index set of `realised` is written with `Even (Fintype.card (Fin n))` and that of `example` with `Even n`. The two types have to be identified by `Fintype.card_fin`.

No blocker or major.

## Checked
**Statements.** For both outputs the text in `module.toml` and the statement environment are the same words. The Lean types say the same up to findings 2 to 4. I read the types, I did not elaborate them. The index type {σ // σ = 1 ∨ Even n} is Σ in both cases.

**Characters and degrees in ℤ/16.** The pairs are (8, χ₁) and (σ, χ_{σn}). I computed the following for every n from 1 to 199: the degrees 8, 1 and, for n even, 15 are different from each other and from 0, no pair is the unit, and the value of the character at the degree is e^{2πis} for the spin s.

| n | pairs (degree, index of the character) | spins |
|---|---|---|
| 8 | (8,1), (1,8), (15,8) | 1/2, 1/2, 1/2 |
| 15 | (8,1), (1,15) | 1/2, 15/16 |
| 16 | (8,1), (1,0), (15,0) | 1/2, 1, 1 |
| 17 | (8,1), (1,1) | 1/2, 17/16 |
| 32 | (8,1), (1,0), (15,0) | 1/2, 2, 2 |

For n = 16 and 32 the characters are trivial and the twists are 1, as for the vacuum, but the degrees are not 0. For general n: χ₁(8) = −1 and χ_{σn}(σ) = e^{2πiσ²n/16}. The punctures depend on n only modulo 16, the spins do not, which `twist-matching` allows. In `cyclic-punctures.matching` the pairs need to be different and not the unit, and nothing else.

**One net.** A is fixed in ⟨1⟩4, before σ and before the odd part. The hypothesis on U is the last clause of `multiplet-completely-rational.net`, and it is word for word the hypothesis `hU` of `multiplet-odd-sector.odd` and of `ramond-multiplet-sector.sector`, with one operator s on every copy. The net does not depend on the frame. X₀ comes from `mobius-sectors-realised.main` after A and before the list, and D' and the solution before A, as the statement needs.

**Pairs in (d).** The representations are the vacuum, π₁ and the π_{2,σ}.

| Pair | Covered by |
|---|---|
| π₁, vacuum | ⟨2⟩1, `localised-odd-sector.intertwiner` |
| π_{2,σ}, vacuum | ⟨2⟩2, `circle_sign` with j' = j |
| π_{2,σ}, π₁ | ⟨2⟩2, `circle_sign` with j' = j₁ |
| π_{2,1}, π_{2,−1} | ⟨2⟩4 and ⟨2⟩5, both directions, n even only |

So every unordered pair is covered for every n. For the first three (d) states one direction, and the other follows by adjoints. No step uses the weights, which would fail for n = 8, and for the last pair for every even n.

**Proof**, other steps.

- ⟨1⟩5: all clauses of `completely-rational-mobius-net` come from the vacuum net. Finite index for all pairs gives it for (0,1) and (2,3), which are bounded with disjoint closures. The heat of `net-dynamics` gives the trace-class condition by `heat-weight-spaces.trace_class`.
- ⟨1⟩9: the formula jq(x,x') = c(x)c(x')j is the hypothesis on π' for the vacuum.
- ⟨1⟩10⟨2⟩3: Q is the P of `fock-representation-rules.parity`, so the two eigenspaces are the even part and its complement. ⟨2⟩5: the representations preserve adjoints on A(I) by the definition of a locally normal family.
- ⟨1⟩11: the hypotheses of `main` on the list. The family is finite, and its spaces lie in the universe of H.
- ⟨1⟩14: all data exist in `Type`, also the frame.

**Inputs.** The eighteen declared types are those of the modules. I took the statements of `ramond-frame-rules`, `ramond-multiplet-inequivalent` and `ramond-multiplet-sector` as given. The last one is still open, so this module rests on it.
