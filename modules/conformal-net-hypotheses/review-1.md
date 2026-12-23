# Review 1 of conformal-net-hypotheses
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6. 2026-12-23.
Verdict: ACCEPT

No blocker, no major, no minor. The three hypotheses of `finite_index` and `uniform_finite_index` follow, on paper, from the truths they name, with our definitions and with the index of the line.
I found no net on any H for which one of them fails, so on paper neither output is void.

## Findings
1. **nit**, truth `split-net-finite-uncountable-dichotomy`: it says "finite μ-index" and does not say which algebra is meant. hAdd rests on this. Add to its notes: "μ_A is the index of A(E) ⊂ A(E′)′ on the circle, where E
   and E′ are unions of two proper disjoint intervals (p. 2); the arc of E′ through ∞ is included."
2. **nit**, notes, "Trace-class heat makes it separable, so where the corollary says anything they are the theorems of the literature". True, but the three hypotheses hold on every H, with no appeal to the heat.
   Morinelli, Tanimoto and Weiner do not assume separability (§2), and by their Theorem 5.4 with Remark 2.3 the space of a local conformal net is separable. So on a non-separable H there is no local conformal net and
   the hypotheses are empty. Say this instead, or in addition.
3. **nit**, notes: hSplit is the one hypothesis whose truth needs continuity of the representation of the diffeomorphisms. The other two sources state axiom G without it. It comes from clause (ii) of
   `diffeomorphism-covariant-net` by the comparison recorded there, whose last part is a paper argument. One clause in the notes would tell the reader where this enters.
4. **nit**, notes, Examples: "none of them but these two is in Lean" contradicts "will, once" in the sentence before. Write "only the trivial net is in Lean now".
5. **nit**, statement of `finite_index`: "the Hilbert space of $A$" comes before $A$. Write "Let $A$ be a local conformal net on $H$" first, or "on a Hilbert space $H$" and later "Let $A$ be … on $H$". The same in the last output.

For the Lean prover, not a finding: step <1>2 is one term, `⟨hAdd A hvac hdiff hs hind, hs, hind⟩` with `hs := hSplit A hvac hdiff`.

## Checked
**The three hypotheses**, against the PDFs in `refs/`. Our class of nets B (`LocalMobiusNet`, `HasUniqueVacuum`, `IsDiffeomorphismCovariant`) lies inside the class of each source.
- *hHaag.* Kawahigashi and Longo, §2.1, p. 6: A(I)′ = A(I′) for irreducible local Möbius covariant nets; the same in Longo and Xu, axioms A to F, and in Morinelli, Tanimoto and Weiner, item 8, p. 5. Irreducible is the
  same as a unique invariant vector (p. 6). I′ is the interior of the complement, as in `ProperArc.compl`. No diffeomorphisms are used. The orientation of the dilations does not matter for A(I)′ = A(I′).
- *hSplit.* Morinelli, Tanimoto and Weiner, Theorem 5.4, p. 21. Their axioms 1 to 6 are ours. Conformal, pp. 7–8, is (D1), (iii) and (iv), for a strongly continuous homomorphism into U(H)/T, which is (D3) with (ii).
  (D2) is an extra condition of ours and only makes the class smaller. `circleDiffeoGroup` has orientation-preserving smooth maps only, as Diff⁺(S¹).
- *hAdd.* Longo and Xu, Theorem 5.3, p. 24, for irreducible, diffeomorphism covariant, local, split nets. Strong additivity there is A(I₁) ∨ A(I₂) = A(I) for I with a point removed. By Möbius covariance this is ours for every
  arc and every point, also ∞.
- *The index in hAdd.* Let I₁, I₂ be bounded with disjoint closures and E = I₁ ∪ I₂. Then E′ is a union of two proper arcs, one of which contains ∞, so E is a 2-interval in their sense.
  A(E) ⊆ A(E′)′ ⊆ `twoArcDual`: the first by locality, the second because the bounded arcs that miss E are some of the arcs in E′. If F is a normal expectation of the
  dual algebra of the line onto A(E) with F(x) ≥ cx, its restriction to A(E′)′ is one of A(E′)′ onto A(E) with the same c. Both are factors (split; also their item 14, p. 6), so the index on the circle is finite.
  The converse is not needed and may fail without strong additivity. Finiteness for one 2-interval is finiteness for all, because the diffeomorphisms carry any one to any other and are implemented.
  Theorem 5.3 needs a *normal* expectation (Lemma 5.2), and ours is normal by definition.
- *Degenerate cases.* dim H = 0: no net, since the vacuum has norm one. H = ℂ: every B is the trivial net, and all three hold (F = ℂ is a type I factor, and A(E) equals its dual). 1 < dim H < ∞: no such B, since the A(I) would be type
  III₁ or ℂ, and ℂ contradicts cyclicity. Non-separable H: finding 2.
- The hypotheses are on all B on H and are used for B = A only. So they are stronger than needed in form, and true.
- I read the statements and definitions in the sources and the proof of Theorem 5.3 (pp. 23–24). I did not check the other proofs of the literature.

**The proof**, every step.
- <2>1: weight 0 means fixed by all rotations; `rotation-invariant-vector.main` has only continuity and positive energy as hypotheses, both fields of `local-mobius-net`. Equality of the two spaces is what `rotation-weights.heat` asks.
- <2>2: all five hypotheses of `rotation-weights.heat` are met, and its three conclusions are those used.
- <2>3: r(θ)r(φ) = r(θ+φ) recomputed; r(2π) = −1, so V(1) = 1 in PSL(2,ℝ). All six conditions of `circle-net-rotations` are covered.
- <2>6, <2>9: clauses (i) and (ii) have the form of the field `implementers`; `index-from-one-pair.main` needs (i) and one bounded pair with disjoint closures, which is `circle-net-one-pair-finite-index`.
- <2>10: the seven fields of `IsCompletelyRationalVacuumNet`, one by one; the vacuum of the net on the circle is that of A by definition.
- <1>2, <1>3: the order Haag, split, additive is right, since the third hypothesis needs the second. No circularity.
- <1>4, <1>5: D′ and the solution come before the net and before H, in the text and in the type. The chiral clause asks exactly for the vacuum-net property and U(R(t)) = X^{it}. Its universe `w` is that of H.
- Remarks: U = e^{−it log X} = e^{itL₀} with L₀ = −log X, so "X = e^{−L₀}" is right. Clauses (iii), (iv) and cyclicity are indeed not used.

**Texts and types.** The statements in `lamport.tex` agree with those in `module.toml` word for word (compared by script, up to white space and the umlaut), and so do the types of the four module inputs with the outputs they name.
The four inputs are accepted or verified. All `\dref` are declared and all declared ones are used. `db.py check` reports nothing for this module. Each output type says what its text says, read clause by clause. `prose.tex` gives the same
argument. The notes agree with the sources except for findings 2 to 4. No Lean was run.
