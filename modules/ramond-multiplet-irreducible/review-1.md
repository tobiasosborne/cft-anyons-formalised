# Review 1 of ramond-multiplet-irreducible
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 31e15f8b.

Verdict: ACCEPT

## Findings

1. **minor**, `title` in `module.toml` and in `\modulehead`. "Pairs of periodic fields of all arcs have only the parity in their commutant" is false for an odd number of fermions: there c₂(d) and Pc₂(d) are in the
   commutant too. The outputs are right. Repair: "Operators that commute with the parity and with the pairs of periodic fields of all arcs", or a similar title that names the condition PT = TP.
2. **nit**, remark after the proof. "only here the hypothesis PT = TP enters" is not accurate. The proof uses it for every number of fermions, in ⟨1⟩14 and ⟨1⟩15, to supply the hypothesis of ⟨1⟩11. What is true
   is that the statement needs it for an odd number only. Repair: "only for an odd number is the hypothesis PT = TP needed".

No blocker, no major.

`ramond-frame-rules.parity` and `ramond-frame-rules.missing` are not proved yet. I took their statements as given.

## Checked

1. **Three forms of the statement.** For both outputs the text in `module.toml` and the statement environment are the same, compared by script. The Lean types say the same: every arc, every number a outside it,
   all pairs of localised vectors and their cuts, and for **pairs** the conclusion for all y, y′ with real mean values. **pairs** has no P and no hypothesis PT = TP, in all three forms.
2. **pairs, truth.** The hypothesis gives only pairs from one arc. ⟨1⟩7 joins two arcs through a unit vector e in both, using c(Be)² = 1. This needs no parity and no property of the missing direction. It holds
   for one fermion and for an odd number.
3. **⟨1⟩1 to ⟨1⟩6.** The three intervals (a_r, a_r + 2/3) and their pairwise intersections: (1/3, 2/3), (2/3, 1), and (1, 4/3), which is (0, 1/3) up to a turn. The three thirds (a_r, a_r + 1/3) cover the circle up to
   three points. A real periodic function that vanishes off I_r is the cut at a_r of a vector localised in I_r: the cut is onto the vectors with real coordinate 0, and the vector determines the function. The
   constant function, which carries the mean value, is covered by the decomposition. B is additive on all vectors, so no case is lost there.
4. **⟨1⟩9.** For an even number M = h₂ and d = 0 works in all later steps. For an odd number the output `missing` gives d with Re⟨By, d⟩ = 0, in the order in which ⟨1⟩11 uses it.
5. **⟨1⟩10 and ⟨1⟩11.** Re-derived with all signs: D = Sc(d) − c(d)S anticommutes with c(u) for u ∈ M and with c(d), so PD is a scalar, D = zP, PDP = D, and PDP = −D from SP = PS.
6. **⟨1⟩14 to ⟨1⟩16.** Re-derived: c(u)T = Zc(u) and c(u)Z = Tc(u) with Z = c(e)Tc(e), so T + Z and P(T − Z) commute with P and with c(u) for u ∈ M.
7. **Computed.** In Clifford models with 2 and 3 complex modes I computed the commutant of all pairs of fields. If no direction is missing it has dimension 2. If one is missing it has dimension 4, and dimension 2
   with P added. This confirms **commutant**, the need for PT = TP in the odd case, and finding 1.
8. **Inputs.** The types of all cited outputs equal the types in their own modules. Every reference in the proof is declared, and every declared input is used.
