# Review 1 of localised-even-index

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). Date: 2026-12-23.

Verdict: ACCEPT

## Findings

1. **nit**, remark (2). It could say why one basis loses nothing: T = R + iRi satisfies T(ix) = −iT(x), so it is antilinear, and its Hilbert–Schmidt sum is the same for every Hilbert basis. The notes in
   `module.toml` say this without the reason. The proof does not need it.
2. **nit**, ⟨1⟩2 and remark. For h = 0 both outputs are true as well, since all algebras are the scalars. The hypothesis h ≠ 0 serves the proof: a unit vector g₀, four nonzero spaces, and the input `two_arcs`.

No blocker, major or minor.

## Checked

- **Statements.** Read against the database entries and the Lean types before the proof. LaTeX and types agree. No upstream row, by ruling 1 of `briefs/goals-2026-12-23.md`. `split` has no u, and F and H share a universe
  there, as the type I factor asks.
- **(Rot) is satisfiable and has the right form.** `split-rotation.exists` (verified) gives it for one fermion, with the same order of the factors: the space of I' to the first, the space of J to the second. The two
  prescriptions are compatible, because V(I') and V(J) are real orthogonal. It is a visible hypothesis, and no V is claimed to satisfy it.
- **One basis.** Both outputs fix (e_k) before (Rot), and each uses one R with this basis. `even-split.split` and `even-expectations.finite_index` ask for summability over one basis only, of any index type.
- **`even-split.split`**, ⟨1⟩4. Hypotheses compared one by one with the type: V = V(J) with Rf = (0,f), W = V(I') with Rf = (f,0), the sum, a unit vector g₀ in V(J') with Re⟨f,g₀⟩ = 0 on V(J). J' is disjoint from J, and
  V(J') ≠ 0 is standard. Output: A(J) ⊆ N ⊆ A(I')'. Haag duality for I' and I'' = I give A(I), not a larger algebra. This is `split-property` with the arcs in the right order. J and I may contain ∞.
- **`even-expectations.finite_index`**, ⟨1⟩5. Hypotheses compared one by one with the type:
  - S = V(G) is standard, since G contains I₃ and its complement contains I₁, and it is the closure of V₃ + V₄ by (ii);
  - S^⊥ = V(Gᶜ) = V(I₁ ∪ I₂) is the closure of V₁ + V₂, since Gᶜ is the closure of I₁ ∪ I₂ and differs from it by at most four points;
  - V₃ and V₄ are real orthogonal, and all four spaces are nonzero;
  - (Rot) with J = I₁ and I = I₂', which is allowed since the closures are disjoint, gives (0,f) on V₁ and (f,0) on V(I₂'') = V₂. This is the order that hR₁ and hR₂ ask for;
  - N is the bicommutant of the algebras of the arcs and M the commutant of the algebras of the gaps, by `two-arc-algebra` and `localised-even-duality.two_arcs`.
- **Order of the arcs.** Nothing in ⟨1⟩5 uses that I₁ lies to the left of I₂. The input `two_arcs` covers both orders.
- **The constant.** 1/4 ≤ is the bound of the input, for x ≥ 0 in the dual algebra. The text and the remark call it a bound, and no value of an index is claimed.
- **Nothing special to one fermion.** Only (i) to (iii), (Rot) and the inputs are used. (iv) and u enter through `localised-even-duality` only, as remark (3) says. There is no ℓ²(ℕ) and no countable index set.
- The Lean names in the remark exist. `scripts/db.py check` passes.
