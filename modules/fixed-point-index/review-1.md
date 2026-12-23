# Review 1 of fixed-point-index
Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (xhigh). 2026-12-23.

Verdict: ACCEPT

## Findings
1. **nit**, <1>9 and <1>12: the unitaries Z_v of <1>7 are not unique (they depend on the splitting W), and E₀ depends on
   them. Say once "fix a choice of Z_v for L₁ = I₃, L₂ = I₄; E₀ is formed with it". <1>12 and <1>13 have to use the same
   choice, and as written they do.
2. **nit**, <1>5: "the commutant of A(I) ∪ A(I′)". I′ reads as the complementary arc. Two arcs L₁, L₂ are meant.
3. **nit**, <1>3, <2>1: the map e has no reference. It is `circle-turn-point`. In <1>7 the unitary W onto H ⊗ H is the one of
   `circle-net-spatial-split`. Neither entry is an input of the interface, and `normal-expectation` and `commutant`, which
   the proof uses by name, are not either. All of them are reached through entries that are inputs, so this is bookkeeping.
4. **nit**, statement in `module.toml`: "along j: K → H" is missing there. The Lamport statement and the Lean type have it.

No blocker, no major, no minor.

## Questions of the orchestrator
- **Gaps.** Complete. The closures are disjoint, so in turn coordinates a < b < c < d < a+1, and this covers every relative
  position. The point at infinity has no special role in <1>3: it may lie in I₁, I₂, I₃ or I₄ or be any of the four end points.
  An arc J that misses I₁ and I₂ also misses their closures, because it is open, and lies in one gap, because it is connected.
- **Dual algebra (bounded arcs only).** Correct for A and for B. If infinity lies in a gap or is an end point of one, that gap is
  not a bounded arc, so its algebra is not among those of the definition. `two-arc-dual-circle.main` is what
  replaces "bounded arcs" by "all proper arcs", and it is applied to each net separately. It needs strong additivity of
  the net in question and nothing else. For B this is the hypothesis hB, which is used here and nowhere else in the proof.
- **Sections C and D.** The average is an expectation onto the algebra of B. It is not formed with operators on j(K): the maps are
  T ↦ V_v*TV_v with isometries V_v = SZ_v*j of K, so it does not matter that Z_v moves invariant vectors (in the model
  below it does). Bimodule property and fixed points follow from V_v ∈ (B(I₁) ∪ B(I₂))′, and this holds because Z_v commutes with
  A(I₁) and with A(I₂)^G, and S with restrictions of D^G. The values are right because of <1>8: on a G-invariant T the sum
  over u is free, so the average over v alone equals the average over G × G, which sends ab to E(a)E(b).
- **Section E.** Right without the commutation of E_A with G. n = E_A(a) need not be invariant, but j*nj = j*n^u j for every u, so j*nj is
  the restriction of the average of n over G, which lies in N^G. The bimodule rule is needed only for x, y ∈ N^G, where
  yj = jY and j*x = Xj*. The lower bound uses j*aj = T and no invariance of E_A(a).
- **Section F.** Checked by hand and by computer for G = S₃, see below. The hypotheses of `dual-expectation.main` hold on K with
  adjoints: E₀ preserves adjoints, so Y(xm₀)* = Y(x*m₀), which is the second equation. N₀ ⊆ M_K, r = g > 0 and mY(1) = 1.
  The smaller commutant is (M_K)′ = D_K and the larger one N₀′ = the dual algebra of B, as needed.
- **No value of the index.** Clear. The statement says "has finite index", which by the database entry is the existence of an
  expectation and of some c > 0. The remark and the notes say that no value is claimed.

## Checked
- Statement. All hypotheses of the Lean type are in the words: separability, finiteness of G, the three properties of A, strong
  additivity of B, disjoint closures, finite index for A for the same pair of arcs. Haag duality of A enters only through the
  splitting, as the remark says. The statement agrees with the literature: Xu, arXiv:math/0004150v1, Theorem 2.6, p. 12 (read
  there), has μ of the fixed points equal to |G|²μ. The constant that the proof gives is c/(2g²), since b = Y(1) has norm 1, and
  c/g² if one drops the summand 1 in `dual-expectation`. This is consistent with Xu's value.
- All steps re-derived: <1>1 (adjoints, G closed under adjoints); <1>2 (the commutant of P is normalised by G, and
  `fixed-point-commutant.main` is applied to P′ with P″ = P); <1>4; <1>5 (N′ and D′ = M contain A(I₃), M′ contains A(I₁), so the
  vacuum is cyclic for each); <1>6; <1>7 (W1bW* = 1 ⊗ b, and b^v ∈ A(L₂)); <1>8 with the order of the indices, (b^u)^v = b^{vu};
  the density argument, where R is an algebra because the two arcs commute; <1>10 to <1>13.
- <1>12 for non-abelian G: (ψ^u)*ψ^v = uψ*ψ^{w}u* with w = u⁻¹v; m₀* is invariant because left translation permutes the
  summands; vu = u only for v = 1. No step uses commutativity of G.
- Numerical test, `scratch/review-g10-c/s3.py` (not tracked). G = S₃, ψ₃ and ψ₄ creation operators on the full Fock space over ℓ²(G),
  whose translates have exactly orthogonal ranges, H = F ⊗ F ⊗ ℓ²(G), Z_v = 1 ⊗ Γ(v) ⊗ 1, up to two particles per factor (dim H₂ = 11094,
  dim K₂ = 1849). The creation operators raise the level, so all relations are exact and nothing is lost by the
  truncation. Errors are at most 2·10⁻¹⁴:
  m₀Z_vm₀*Z_v* = 6δ_{v,1}; m₀E₀(m₀*x) = x for a random x without invariance; mm* = 6 and mY(x) = x|K on K; E₀(m₀*x) commutes with G × G
  for x ∈ M^G; Xm = mY and X*m = mY*; mb = 1; T ↦ mTm*/6 maps N₀′ into (M_K)′; j*E₀(a)j is the restriction of the average over G × G.
  T ≤ (‖b‖² + 1)mTm* and E(T) ≥ T/6 hold for the positive T tested. Controls that should fail do fail: m₀*x itself
  does not commute with G × G, a random T ∈ N₀′ is not in (M_K)′, and Z_v does not preserve j(K).
- `charged-isometries`, taken as given: neither `exists` nor `absorb` looks false to me. `absorb` follows from `exists`
  with jS = g^{-1/2} Σ_u uψ. For `exists` I tried nets with a centre common to all arcs, where a symmetry could permute the
  summands: the split property excludes them. I did not review the proof.
