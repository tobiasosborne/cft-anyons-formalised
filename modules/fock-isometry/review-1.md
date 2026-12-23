# Review 1 of fock-isometry
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **minor**, output `even`, type and `module.toml` statement against step ⟨1⟩8: the Lamport statement assumes that (c, Ω) and (c₂, Ω₂) are Fock
   representations. The type of `even` has only `hj`, `hj₂`, `hU`, `hUc`, and the statement in `module.toml` does not name the assumption either.
   Step ⟨1⟩8 needs it, because `exists_parity` and `parity` do. The typed version is nevertheless true, by a shorter argument without parity.
   For T in the algebra 𝔄₀ of c there is T₂ in the algebra 𝔄₀ of c₂ with UT = T₂U (true for c(f)c(g) with T₂ = c₂(uf)c₂(ug), and
   preserved by scalars, sums and products). So U(TΩ) = T₂Ω₂, and by continuity U maps ran j into ran j₂. Then ⟨2⟩3 and the QED as written.
   Repair: either keep the type and let Lean use this argument, or add `hc`, `hc₂` to the type. I recommend the first, it changes no interface type.
2. **nit**, statement and first line of the proof: "not necessarily complete" is of use for `isometry` and `even` only. A Hilbert basis in the
   sense of Mathlib is an isometry of h onto ℓ²(ι), so in `basis` h is complete anyway. ⟨1⟩15 needs only that the span of the e_k is dense.
3. **nit**, output `basis`, type: `{H : Type v}` uses a universe `v` that the type does not declare. One basis serves all even parts on spaces H of
   one universe. This is enough for the consumers, which use one H for each application.
4. **nit**, `module.toml`, notes: that second quantisation maps words to words is not an output. It is immediate (U a*(f) = a₂*(uf) U), and
   `majorana-ring-heat` ⟨1⟩3 proves it for itself. The library has it as `map_fieldCreation_word`. No change is needed.

No blocker, no major.
## Checked
**Statement.** `isometry` and `even`: true for u that is not onto, for h = 0 (F is the line of Ω) and for h, h₂ not complete. `finite`: only the
injectivity of j is used. `basis`: the product of the list in the type is a*_{i₁}⋯a*_{i_k}Ω with i₁ on the left, as in the text.

**Signs.** Re-derived with the inner product linear in the second slot. For ⟨f,g⟩ = x + iy: Re⟨f,ig⟩ = -y, Re⟨if,g⟩ = y, Re⟨if,ig⟩ = x. So
{a*(f),a*(g)} = ¼(2x + 2iy - 2iy - 2x) = 0 and {a(f),a*(g)} = ¼(2x + 2iy + 2iy + 2x) = ⟨f,g⟩. a*(if) = i a*(f). ⟨1⟩4 follows.

**Density when h is not complete.** ⟨1⟩3 and ⟨1⟩5 use the cyclicity of Ω and words in arbitrary vectors of h, never a basis or a limit in h. The
span W is invariant under a(f) and a*(f) for every f in h, its closure is all of F. In ⟨1⟩7 only F₂ has to be complete, and it is. The pair
argument is sound: R is invariant under A(f) and B(g), ⟨2⟩3 is an induction for all of R at once, and ⟨2⟩5 shows that R is a graph.

**Basis.** ⟨1⟩11 also for lists with repetitions (there v(l) = 0 is not needed). ⟨1⟩13: both the norms and ⟨a*_i a_i b_S, b_T⟩ = ⟨a_i b_S, a_i b_T⟩ = 0
for i ∈ S∖T. ⟨1⟩14: all three cases, also for k ∈ Q; the induction is on the list after the least element, so the order of S∪{k} is right.
⟨1⟩15: G is closed because ‖a*(f)‖ ≤ ‖f‖. ⟨1⟩16: the sign of the parity is (-1)^{|S|}.

**Numbers.** Fock representations of ℂ^{2r}, r = 1, 2, 3, conjugated by a random unitary and with the modes in a random order in the Jordan–Wigner
matrices, embedded in the one of ℂ⁸: relations, vacuum condition, orthonormality of (b_S), and the map b_S ↦ b_{uS} intertwines c(f) and c₂(uf)
for a random complex f. All errors are below 10⁻¹² when the inclusion of the modes keeps the order.

**Inputs.** The six cited outputs and definitions are used with their hypotheses. The remark on the Lean file is right: `exists_pairs` in
`FockRepresentationRules.lean` is stated for an isometry u that need not be onto. It is private, so it must be made public or moved.
