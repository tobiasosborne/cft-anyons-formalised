# Review 1 of reference-vacuum-copy
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22. Read at ad5658c.
Verdict: ACCEPT WITH MINORS

No blocker, no major. The three statements are right and the argument is complete.

## Findings
1. **minor**, preamble of the proof, ⟨1⟩1 ⟨2⟩2 and its QED (also `prose.tex`): I' is introduced as "the interior of its complement, which is a
   proper arc". This is the database entry `complementary-circle-arc` with the macro `\NetArcCompl`, and the entry is not a declared input. The Lean
   proof uses it (`I.compl`). Repair: add the input `complementary-circle-arc` to `module.toml`, write `\NetArcCompl{I}` and cite the entry.
2. **nit**, `module.toml`, input `turn-arc`: cited in neither text. It is needed at ⟨1⟩5 ⟨2⟩4 ⟨3⟩3, where `commute_middle` speaks of the arc
   from x_j − r_j to x_j + r_j. Cite `\dref{turn-arc}` there.
3. **nit**, ⟨1⟩4: the step has no claim, only the definition of θ_k, and its QED proves nothing in particular. ⟨2⟩3 then claims that some k exists,
   although k is fixed by the step. Repair: state ⟨2⟩1 to ⟨2⟩3 as the claims of ⟨1⟩4, the first two "for every integer k".
4. **nit**, ⟨1⟩4 ⟨2⟩1: the formula (1 + iq)/(1 − iq) is `net-cayley`, which is not declared. The entry `circle-turn-point` states the value
   tan(πt) for |t| < 1/2, so the computation can go, or the entry can be added.
5. **nit**, ⟨1⟩5 ⟨2⟩4 ⟨3⟩4: `commute_place` needs strong additivity and `commute_middle` in ⟨3⟩3 needs n ≥ 2 and the transitions. All hold by
   hypothesis. Name them, because this is the only place where the two-copy property of W_i enters.
6. **nit**: `scripts/db.py check` reports `tex/all.tex` and `dag.md` as stale. Run `db.py build` before landing.

## Checked

**Statements.** Each LaTeX statement says what its Lean type says, including the closed interval in the cell hypothesis, the lift x_0 + 1 at the seam
and the cyclic index i + 1.
- *n = 2.* The two closed enlarged cells cover the circle and meet exactly in the two closed middles. So a cell qualifies if and only if ∞ lies in no
  closed middle. The hypothesis is needed for this argument and the notes say so.
- *n ≥ 3.* One of the cells 0, 1, n − 1 always qualifies. I re-derived ⟨1⟩6. A random test (about 230 000 cuts, n = 2 to 5, radii below 1/8) gave no
  counterexample for n ≥ 3, and agreed with the criterion above for n = 2.
- *Closed or open.* If ∞ is an end point of the enlarged cell, the arc (p_1, p_4) is not bounded and ⟨1⟩3 gives no transporter. The closed interval
  is the right condition.

**The points of the task.**
1. *Transfer, ⟨1⟩2.* W_0 exists since n ≥ 2. The map f is well defined and isometric by the inner products, and onto by closed range and two density
   arguments. No separability is used. Only the unitarity of W_0 enters.
2. *Criterion, ⟨1⟩1.* For bounded I the arc I' contains ∞, so π is needed on all proper arcs, and `IsPasted` gives that. V depends on I only, as the
   order of quantifiers in `circle-net-local-rigidity` demands. Rigidity on the tensor power is the derived rule of that entry.
3. *Chart, ⟨1⟩4 and ⟨2⟩3.* One k serves all four turns, so the four points are ordered and all arcs are bounded.
4. *Middle of cut i + 1 in slot i.* `commute_middle` for j = i + 1 allows the slot j − 1 = i. For i = n − 1 the shift by one turn is right. For
   n = 2 both middles use slot i, once as j and once as j − 1, which is correct.
5. *Transporter, ⟨1⟩3.* The target arc (p_4 + 1, p_4 + 2) is bounded and off (p_1, p_4). So uη(a)u* = a on all of A((p_1, p_4)), which is
   the hypothesis `huK` of the transport.
6. *Conjugate, ⟨2⟩2, ⟨2⟩5, ⟨2⟩6.* The direction is right: Tλ(a)T* = λ(η(a)), λS_0 = S_0ρ and ρ(η(a))R = Ra give λ(a)T*S_0R = T*S_0Ra.
   η(X) ⊆ X uses a bounded arc that contains J and C.
7. *From bounded to all arcs.* Only the last step does this, through `line_intertwiner`. Strong additivity enters there, in the transport and
   in `commute_place`. Inner continuity enters only there.

**Hypotheses.** All are used: spatial arcs in ⟨1⟩1, local rigidity in ⟨2⟩2, the transitions in ⟨3⟩3 and the unitary W_0 in ⟨2⟩2. That ρ is localised and
transportable is not used, in the text or in Lean.

**Text and Lean.** Same route and same choices. Lean applies the criterion to bounded arcs only, and has ⟨1⟩2 to ⟨1⟩4 as rules of
the entries in `Defs/`. I found no difference in content.

**Notation.** All project macros are in `tex/macros.tex`. Apart from finding 1 no term is defined in the module.
**Source.** L76 §3 and L62 §§1–2 at a19ec78, for the vacuum only. The source puts ∞ off the closed enlarged cell; here ∞ is fixed and the cell is
chosen, as the notes say.

## Not checked
The Lean build (taken from the task), the proofs of the declared inputs, the derivation of local rigidity and of the spatial property from the
literature, and any non-trivial net that satisfies all hypotheses together.
