# Review 1 of filter-current

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5 (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, `module.toml`, `current_flux.type`. The binders `(R ...) (hR ...)` currently scope over both conjuncts. The statement and ⟨1⟩5 give the local bracket under the Temperley–Lieb hypotheses alone. Keep the local bracket as the first conjunct and make the second conjunct `(∀ R : ℝ[T;T⁻¹], (1 + T 1) * R = Q → ...)`. The distinction applies even to `W = 1 + T 1` and `Q = T 1`, for which evaluation at `-1` rules out such an `R`.
2. **Minor**, `module.toml`, `current.type` and `current_flux.type`. Encode the coarse-to-fine index in both Laurent sums as `2 * (j.val : ZMod (2*N)) + (l : ZMod (2*N))` with `j : ZMod N`. The displayed Lean expression `2*j + l` mixes the coarse group and the Laurent exponent. Use `Q.coeff.sum` and `R.coeff.sum` in the respective sums.
3. **Nit**, `module.toml` notes. The flux multiplier is \(i\kappa(\bar z-1)\). Calling it \(\bar\gamma\) requires real \(\kappa\), as in R17′. Use the explicit multiplier for the complex-\(\kappa\) generalization.

## Checked

- Compared the two Lamport outputs with both interface statements and R17′ §2 and §3 Step 6 at `213a115`, including the linked review. The scalar identities hold for complex \(\kappa\) with the multiplier displayed in each output.
- Re-derived ⟨1⟩1–⟨1⟩4 from the two neighbors and \(w_l=q_l+q_{l+1}\). In the second term take the new exponent index to be the old one plus one. The resulting two-site backward shift multiplies the coarse sum by \(z\) via the bijection \(j'=j-1\) of the entire coarse ring. The integer sums use finitely supported sequences extended by zero, so the change of index has no endpoint term.
- Re-derived ⟨1⟩5 including its nested steps. At \(2N=6\) the four contributing sites are distinct and \(s-1,s+1\) have cyclic distance two. The two middle terms cancel the contributions with \(d\), and the outer terms give the two nested commutators with opposite signs. The hypotheses displayed in the statement suffice.
- Re-derived ⟨1⟩6 using \(q_l=r_l+r_{l-1}\). The new exponent index for the second contribution is the old one minus one. The resulting two-site forward shift gives \(z^{-1}=\bar z\) by \(j'=j+1\), including \(z=1\). Checked both filtered identities and the local bracket on a six-site spin ring with \(U_s=I-\mathrm{Swap}_{s,s+1}\), a filter with negative and positive exponents and complex \(\kappa\).
