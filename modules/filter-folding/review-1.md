# Review 1 of filter-folding

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5 (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, `module.toml`, `energy.type`. The invariance binder currently governs moment nonnegativity as well as the energy identity. Put `(∀ l q, 0 ≤ c.moment l q)` outside the invariance implication to match the unconditional claim in the Lamport statement and ⟨1⟩7.
2. **Nit**, Lean evaluation in `splitting`, `folding` and `energy`. Use the same complex evaluation in all three outputs, for example `LaurentPolynomial.eval₂ (algebraMap ℝ ℂ) (Units.mk0 t ht) W` at \(t\ne0\), and the corresponding expression at \(-t\). In `energy`, bind \(t\) as in `folding` and cast the real right-hand side to \(\mathbb C\).
3. **Nit**, `prose.tex`, first-moment paragraph. Say “Let \(g(n)\) be \(a\) times the expectation at \(s=0,r=-n\)” to remove any ambiguity about the factor \(a\).

## Checked

- Compared the interfaces, Lamport statements and prose against R17 §3 Steps 1–3 and R18 §3 “Folding” and “Odd moments are local,” including both reviews at `213a115`. The \(2N\) normalization and the word lengths are consistent.
- Re-derived ⟨1⟩1–⟨1⟩4. For each exponent \(l\), the parity coset is enumerated once by \(j\mapsto2j+l\), which allows different exponents to land on the same fine site. Expanding \(G^l\) and shifting every letter requires words of length at most \(l+2\). The mixed terms each gain \(-1\) because \(k+N\) and \(k\) differ by \(N\) modulo \(2N\). This remains true at \(N=1\) and at \(N=2\) when \(k+N=-k\) for odd \(k\).
- Re-derived ⟨1⟩5–⟨1⟩7. Adjointness supplies the second squared norm, giving the factor \(\kappa^{2n}\). The two terms with \(G\) adjacent to the ground bra or ket vanish in the double commutator, giving a factor \(\kappa\) for energy. Even powers give squared norms and odd powers give the positive quadratic form of \(G\). Checked splitting, folding through \(n=2\) and energy on two-, four- and six-site matrix chains with wrapped Laurent exponents and negative \(\kappa\).
- Re-derived ⟨1⟩8 and its nested steps. Each displacement occurs \(2N\) times, and the commutator range leaves only the five distinct classes \(-2,\ldots,2\) for \(N\ge3\). The inner commutator has norm at most \(4u^2\), giving the bound \(8|a|u^3\) for each coefficient. Since the moment is real and even on the grid, taking the real part of its average at \(q,-q\) preserves each grid value and gives \(|b_1|,|b_2|\le16|a|u^3\). The constant term cancels at \(q=0\), and the cosine identities give \(A=-2b_1-8b_2\) and \(B=8b_2\). The bounds \(160|a|u^3\) and \(128|a|u^3\) imply the stated \(400|a|u^3\).
