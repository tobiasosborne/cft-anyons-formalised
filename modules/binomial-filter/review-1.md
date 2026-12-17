# Review 1 of binomial-filter

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5 (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, `module.toml`, `shortest.type`. The prose and Lamport statement include the support lower bound and both explicit forms. Move the normalization and window hypotheses inside a conjunct for the normalized classification, then add the two specializations there. Put the support lower bound in its own conjunct so it applies to every nonzero divisible Laurent polynomial. An exact replacement is below, with the current Mathlib spelling of support and evaluation.

   ```lean
   {K : Type*} [Field K] [NeZero (2 : K)] (m : ℕ) :
     let X : K[T;T⁻¹] := LaurentPolynomial.T 1
     (∀ (P : K[T;T⁻¹]) (L R : ℤ), P ≠ 0 → (1 + X)^m ∣ P →
       P.coeff.support ⊆ Finset.Icc L R → (m : ℤ) ≤ R - L) ∧
     (∀ (W : K[T;T⁻¹]) (l₀ : ℤ), (1 + X)^m ∣ W →
       W.coeff.support ⊆ Finset.Icc l₀ (l₀ + (m : ℤ)) →
       LaurentPolynomial.eval₂ (RingHom.id K) 1 W = 2 →
       W = LaurentPolynomial.C ((2 : K) ^ (1 - (m : ℤ))) *
           LaurentPolynomial.T l₀ * (1 + X)^m ∧
       (m = 3 → W = LaurentPolynomial.C ((4 : K)⁻¹) *
           LaurentPolynomial.T l₀ * (1 + X)^3) ∧
       (m = 4 → W = LaurentPolynomial.C ((8 : K)⁻¹) *
           LaurentPolynomial.T l₀ * (1 + 4*X + 6*X^2 + 4*X^3 + X^4)))
   ```

## Checked

- Read the R17 and R18 register rows, R17 §2 item 3 and §3 Step 5, R18 §4 second bullet and both linked reviews at `213a115`. The general order and field in the interface preserve the real specializations in the source.
- Re-derived ⟨1⟩1–⟨1⟩4 by endpoint multiplication. At either extreme exactly one pair contributes a nonzero product. The divisor therefore adds precisely \(m\) to the difference of the extreme exponents. The argument includes \(m=0\), negative exponents and gaps within a support window. For instance, at \(m=3\) in characteristic three the divisor is \(1+t^3\), with two occupied indices spanning four consecutive indices.
- Re-derived ⟨1⟩5–⟨1⟩6. The prescribed window pins both quotient endpoints to \(l_0\). Evaluation at one fixes its coefficient, and the expansions hold in every allowed characteristic. The suggested replacement proposition elaborated against the checkout's Mathlib.
