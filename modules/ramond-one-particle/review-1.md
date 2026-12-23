# Review 1 of ramond-one-particle

Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6 (high). Date: 2026-12-23.

Verdict: ACCEPT

## Findings

1. **minor**, ⟨1⟩2 to ⟨1⟩4 and the remark. The remark says that the interface declares no truth for the Fourier basis. It does: `mathlib-fourier-l2-basis` is an input, and the proof
   never cites it. Repair: prove ⟨1⟩3 and ⟨1⟩4 by `\tref{mathlib-fourier-l2-basis}`, drop ⟨1⟩2 and ⟨2⟩1 to ⟨2⟩3 under ⟨1⟩3, and delete the first two sentences of the remark. The argument as
   written is also correct, so nothing depends on this. In Lean, use `fourierBasis` directly.
2. **minor**, ⟨1⟩1. The transport of the measure is justified by `\dref{turn-space}`, which does not say it. Cite the declared input `\tref{mathlib-addcircle-ioc}` with s = a and T = 1. It is
   stated for (a, a+1], and the point a+1 is a null set.
3. **nit**, remark, last sentence. If a − a′ is an integer, the two cuts of every x differ by the constant sign (−1)^(a′−a). "In general" covers this, but a − a′ ∉ ℤ would be exact.

No blocker, no major, 2 minors, 1 nit.

## Checked

- **There is no upstream source row.** I compared the interface with `db/definitions/ramond.toml`, the Lean definitions and §2 of the brief, and proved the claims again. The prose of the
  statement and the Lean types agree.
- **Coordinate 0.** For real k, conj k̂(n) = k̂(−n), so k̂(0) is real and ‖k‖² = |k̂(0)|² + 2Σ_{n≥1}|k̂(n)|². This forces the factor 1 at n = 0 and √2 at n ≥ 1. Conversely, y₀ real is exactly the
  condition at n = 0 for the family y₀, conj(y_n)/√2, y_n/√2 to belong to a real function.
- **Range in `cut`.** C_a maps R onto R₀, not only into it. For k ∈ R₀ the function e^{−πit}k on (a, a+1) satisfies conj f = e^{2πit}f there, and both sides have period one, so it holds everywhere up
  to a null set. So the range of B_a is all of {Im y₀ = 0}. The constants are included.
- **Measure zero.** The step from (a, a+1) to ℝ/ℤ omits one class. The step to ℝ is a countable union of translates. In ⟨1⟩18 the exceptional set is a countable union over the translations j. No
  measurability of the arc is needed, since only null sets are compared.
- **Algebra of ⟨1⟩2 to ⟨1⟩4**: g, h ∈ R, conj(g)h real, the pairing n ↔ −n−1, and p_{−n−1} = conj p_n, q_{−n−1} = conj q_n. All correct.
- **`sign`.** A₀ + m is connected, lies in A and avoids a′ and a′+1, so it lies in (a′, a′+1). Hence m depends on I, a, a′ only and one sign serves all x. The argument uses only that the points of a
  and a′ are not in I. So the point of a may be an end point of I. The lift may cross an integer. The point ∞ = p(1/2) plays no role, because t ↦ p(t) is a homeomorphism of (a, a+1) onto the circle
  without p(a) in the topology of the one-point compactification.
- **Numerically** (30000 points, a real antiperiodic F on the lift of an arc): y′ = ±y with the sign (−1)^m, Im y₀ = 0 and ‖y‖ = ‖x‖ up to 3·10⁻¹⁰, for lifts (0.8, 1.3), (0.4, 0.6), (0.01, 0.99)
  and (0.3, 1.2). These include arcs across an integer and through ∞, cuts at both ends of the arc, and cuts several turns away. Both signs occur.
