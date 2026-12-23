# Review 1 of localised-even-net

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

Read at commit 020bcfa6. No upstream row (briefs/goals-2026-12-23.md, ruling 1), so the statement was judged on its own.

## Findings

No blocker, no major, no minor.

1. **nit**, step ⟨1⟩4: that every point of the circle is some x(t), and that t ↦ x(t) is a quotient map followed by a homeomorphism, is used without a reference. Add `\dref{circle-turn-point}`.
2. **nit**, notation: S is a set of points of the circle in the hypothesis on u and a finite subset of κ in the basis. No step mixes them. Nothing to do in Lean.

## Checked

**Statement.** Both outputs are true, and the LaTeX agrees with the Lean types. For h = 0 the hypotheses of `net` hold with κ empty, H has dimension one, and the conclusion is right. `noncommutative` excludes h = 0,
where it is false. The hypotheses force exp(2πiE_k) = −1 (θ = 2π, u(−1) = −1), so E_k is half an odd integer; the sums over sets with an even number of elements are integers, as the period 2π of the rotations in the
quotient needs. All fields of `LocalMobiusNet` are covered: monotony, locality, continuity, covariance, energy, norm, invariance and cyclicity of the vacuum.

**Nothing special to one fermion.** Only clauses (i) to (iv) of the localisation and the hypotheses on u are used. ⟨1⟩12 is about W that implements u(g) itself; its uniqueness comes from the irreducibility of the
fields and WΩ = Ω, not from the localised spaces. No step says that an operator that preserves all V(S) is a scalar, and the remark says that this fails. Computed for a constant rotation that mixes two modes: its second
quantisation fixes Ω and is not a scalar on the even part.

**The quotient by ±1** (⟨1⟩6 to ⟨1⟩11). Γ(u(−1)) fixes Ω and anticommutes with the fields, so by `parity` its fixed vectors are the range of j. It commutes with Γ(u(g)), so T(g) exists, is a homomorphism and is unitary (isometric, with
inverse T(g⁻¹)). The centre is {1, −1} by the two unipotent matrices, and T(−1) = 1. Continuity: the clause of `fock-representation-rules.unitary` with X = SL(2,ℝ) needs exactly the continuity of g ↦ u(g)f for each f; it passes
through the isometry j, and to the quotient because the topology of the Möbius group is the quotient topology by its definition.

**Finite dimension forces h = 0** (⟨1⟩4, ⟨1⟩5). Re-derived. The least real dimension over all proper arcs exists. Clause (iv) for the vector 0 gives J with closure in I. I without the closure of J is open, and not empty because the
circle is connected and I is not the whole circle. So V(I) = V(J) = V(K) with J and K disjoint, V(I) is real orthogonal to itself, and density of its complex span gives h = 0. In ⟨1⟩4 the two intervals of turns are disjoint modulo one
since ε ≤ 1/4.

**Orthogonality of disjoint arcs** (⟨1⟩2). Measurability is needed for I only, and I is open. Common end points do no harm, since J lies in the full complement of I.

**Energy and signs** (⟨1⟩18, ⟨1⟩19). g_θ is the matrix of the definition of the rotations. The product of exp(iE_kθ) over S is exp(iθE_S). The inner product is conjugate linear in the first entry, which gives exp(−iθ(E_S − n)), and
θ = π/(E_S − n) gives −1. This is `HasPositiveRotationEnergy` with its sign. The vectors b_S are complete because the odd B_S are orthogonal to the range of j. Computed for three modes with E = 1/2, 3/2, 5/2: even energies 0, 2, 3, 4, and
the rotation by 2π is the parity.

**Two elements that do not commute** (⟨1⟩21 to ⟨1⟩23). At most two real dimensions would put V(I) into the span of two vectors, hence dim h finite and h = 0. The identity j(ab − ba) = 2c(v₀)c(v₂)j was re-derived and computed; the norm on
the vacuum is 2.

**Cited inputs.** The hypotheses of all eleven module outputs are met. The input types in the interface agree with the types of the outputs they name, and the cited references are exactly the declared inputs (compared by a script).
