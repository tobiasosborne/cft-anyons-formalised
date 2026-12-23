# Review 1 of ramond-multiplet-inequivalent
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 31e15f8b.

Verdict: ACCEPT

## Findings

1. **minor**, `title` in `module.toml` and in `\modulehead`. "inequivalent to the vacuum, to the odd part and to each other" is false in its last part for an odd number of fermions: the two parts are then equivalent,
   by the field of the missing direction. The output **parts** has the right hypothesis. This matters more since `ramond-multiplet-sector.sector` covers both parts for every number of fermions. Repair: "and, for an
   even number of fermions, to each other".
2. **nit**, input `ramond-one-particle.sign`. Only the remark after the proof cites it, and the proof does not need it. Drop the input and the citation in the remark and in the prose, or keep both knowingly; the
   Lean file has no use for the import.

No blocker, no major.

`ramond-frame-rules.parity` and `ramond-multiplet-irreducible.pairs` are not proved in Lean yet. I took the first as given. The second is reviewed next to this file, with the verdict ACCEPT.

## Checked

1. **Three forms of the statement.** For both outputs the text in `module.toml` and the statement environment are the same, compared by script. The Lean types say the same. In **circle_sign** j₂ and j′ are arbitrary
   linear isometries, in the text and in Lean, so one output covers the vacuum and the odd part, and either periodic part. In **parts** j₃ has the orthogonal complement of the range of j₂ as its range.
2. **The hypotheses can be met.** Another number a outside the same arc changes the cuts of both vectors by one common sign, so the condition on π_I for all a is consistent. The maps π_I need not be multiplicative or
   linear, and the proof uses neither.
3. **⟨1⟩2, the sign.** Re-derived. On (1, 1 + a), k(t) = −exp(πit)f(t). If k vanishes on (0, a), the cut at a is y. If k vanishes on (a, 1), it is −y. At a₁ = 1/3 the vectors x₂ and x₃ are of the first kind. At
   a₂ = 2/3 x₃ is of the first kind and x₁ of the second. This gives exactly one sign.
4. **⟨1⟩4.** J₁, J₂ ⊂ (0, 2/3), J₂, J₃ ⊂ (1/3, 1), and J₃, J₁ + 1 ⊂ (2/3, 4/3). In the third product the order (X₃, X₁) is the one used in ⟨1⟩5 and ⟨1⟩6.
5. **⟨1⟩5 to ⟨1⟩7.** The hypothesis on π is applied from right to left, each time to a vector in the range of j₂. L = −1 on K and L′ = 1 on K′. TL = L′T uses the intertwining once for each of the three arcs, so T = −T.
   No weight enters, so eight fermions are no exception. The frame enters only through its norm on vectors with real mean values, so the parity of the number of fermions does not matter.
6. **⟨1⟩8 to ⟨1⟩12.** Q = j₃Tj₂* commutes with the localised pairs on both summands. It does not commute with P, so the output **pairs** is needed and not **commutant**, and **pairs** has no such hypothesis. For an even
   number the frame is onto, so Q commutes with all products of two fields, and `odd-part-rules.commutant` applies with the P of `exists_parity`. Then j₃Tξ = (z + w)j₂ξ lies in two orthogonal spaces.
7. **Computed.** In Clifford models with 2 and 3 complex modes the space of intertwiners between the two parts has dimension 0 if no direction is missing and 1 if one is. This confirms **parts**, the need for its
   hypothesis, and finding 1.
8. **Inputs.** The types of all cited outputs equal the types in their own modules, and every reference is declared.
