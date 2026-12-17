# Review 1 of local-commutator-bound

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5.
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, interface `mode_bracket`. Cast both integer frequency products explicitly into `ZMod N`, writing `((s * m : ℤ) : ZMod N) * j + ((s' * n : ℤ) : ZMod N) * l`. The current expression needs a mixed `HMul ℤ (ZMod N)` instance. The explicit casts give the phases of `latticeMode`.
2. **Minor**, interface and statement `mode_bracket`. The registered prose definition of lattice modes specifies chiralities \(\pm1\), while the Lean definition takes arbitrary integers. For the arbitrary-integer output, call the inputs “the expressions given by the lattice-mode formula” so the generality is explicit in the interface as it is in the Lamport statement.
3. **Nit**, interface `fdiff_geometric`. Parenthesise the iterate as `(Δ_[1]) ^[p]` to avoid the `]^` token under the umbrella Mathlib import.

## Checked

- Compared the outputs with R1 §3, Steps 2 and 4, and the linked review at `213a115`. The complex normed algebra hypothesis supplies the scalar norm bound and submultiplicativity. Centrality of scalar multiples of the unit and bilinearity give `mode_bracket` even at zero modes and for arbitrary integer frequencies. The geometric identity follows from \(z^{m+1}=z^m z\) for nonzero \(z\). For \(p=0\) it is the identity operator, including at \(z=1\) and on the empty sum. All three propositions elaborate with the explicit casts and parenthesised iterate.
- Checked the representative interval \(-N<2\tilde x\le N\) against `ZMod.valMinAbs`. The positive antipodal representative is used once for even \(N\). For each fixed \(l\), translation by \(-l\) is bijective, and the surviving residues inject into \(\{\pm1,\ldots,\pm R\}\). The actual per-site count is \(\min(2R,N-1)\), so the bound uses no restriction on wrapping. Checked the count and phase inequality numerically for \(1\le N\le20\), \(0\le R\le2N\), and both signs. The sine estimate bounds the phase using any shortest representative, regardless of ties.
- The norm contribution of a surviving pair is at most \(2M^2(2\pi R/N)^p\), and the count gives exactly the stated upper bound. For \(N=1\) only the diagonal occurs and its phase factor is zero for \(p\ge1\). For \(R=0\) the far commutators vanish and the same diagonal argument gives zero on both sides. The restriction \(p\ge1\) in `bound` is essential. For \(N=1,R=0,p=0\), the matrix units \(a_0=E_{12}\), \(b_0=E_{21}\), with \(u_{00}=1\), give a nonzero commutator against a zero right-hand side. This example satisfies the range hypothesis.
