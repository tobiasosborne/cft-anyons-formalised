# Review 1 of localised-even-duality

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). Date: 2026-12-23.

Verdict: ACCEPT

## Findings

1. **minor**, remark, "For Lean". `exists_mobius_contraction`, `tendsto_re_inner_zero`, `IsFockRep.tendsto_inner_field_mul` and `mem_evenAlgebra_union_commutant_of_tendsto` exist and do not mention
   `majoranaSpace`, but they lie in `Results/Nets/MajoranaDuality/`, the parts of another module. `scripts/db.py` rejects such an import, and declaring `majorana-duality` as an input would make a cycle once that
   module becomes the case V = majoranaSpace, as the notes plan. Repair: say in the remark that these files move to parts of this module or to `ForMathlib/` first, and that `majorana-duality` imports them from there.
   The mathematical proof does not depend on this.
2. **nit**, `module.toml`, notes: "the five properties of a fermionic standard localisation". The definition has four, (i) to (iv). Only the Lean structure has five fields.
3. **nit**, remark (1) and notes: for h = 0 the outputs `two_arcs` and `additive` are true too, because H is one-dimensional and all algebras are the scalars. The notes say so for `additive`. The hypothesis h ≠ 0
   serves the proof and not the truth of the statement. One clause in remark (1) would say it.

## Checked

- **Statements.** Read against the database entries and the Lean types before the proof. The three types agree with the LaTeX. No upstream row, by ruling 1 of `briefs/goals-2026-12-23.md`. `haag` has no
  hypothesis on h or u. The covariance hypothesis is on images of sets under the class of g, as the proof uses it.
- **Nothing special to one fermion.** Only (i) to (iv), the covariance and unitarity of u(g_n), and the verified rules for Fock representations and even algebras enter. No ℓ²(ℕ), no functions on the circle, no
  separability, no continuity of u, no basis. The measurability in (ii) is asked for S only and is used for S = I and S = I₁, which are open.
- **Arc duality**, ⟨1⟩2 and ⟨1⟩3. Cutting the circle at an interior point of the complement makes every proper arc, also one through ∞, an interval (a,b) of turns. So at most two points are missing, and (i) with (ii)
  gives V(I)^⊥ = V(I'). `even-duality.duality` then gives `haag`, also for h = 0.
- **Contraction**, ⟨1⟩5. An interior point r of the complement goes to ∞, by −1/(x−r) or the identity. So p is finite in the new chart also when p = ∞, and I₁, I₂ are the two components in either order. Recomputed: the
  determinant, d_n x = q + 4⁻ⁿ(x−q), both one-sided inclusions with their signs, and the shrinking into a neighbourhood of p.
- **Nonzero scalar**, ⟨1⟩6. If λ = 0 for all pairs, V(I₂) is orthogonal to the dense space V(I₁) + iV(I₁), so it is 0, and it is standard, so h = 0. This is the only use of h ≠ 0. Unitarity over ℂ keeps the
  complex number λ, not only its real part.
- **Weak convergence**, ⟨1⟩7. Real orthogonality to V(J) holds from some n on, because p is not in the closure of J. (iv), the uniform bound and V(I_i)^⊥ give all of h. Only real parts are claimed and only real
  parts are used.
- **Weak limit**, ⟨1⟩8. Rederived the commutator with its signs, the relation of a(k) and b(l), the density of Y, the value ⟨Ω,X_nΩ⟩ = ⟨x_n,y_n⟩ = λ, and both closed-subspace arguments. The identities also hold
  numerically in a three-mode Fock space to 1e-15. The limit is λ·1 weakly, with the inner product linear in the second slot.
- **Additivity**, ⟨1⟩9. The two commutant relations compose because c(y_n)c(g₀) keeps j(H). The fixed factors c(f₀) and c(g₀) may be moved out of the limit. After cancelling λ this is the hypothesis of
  `even-algebra-rules.join`, with unit vectors. `mono` needs V(I) in the closed real span, which (i) and (ii) give.
- **Two arcs**, ⟨1⟩10. The claim is symmetric in the arcs, so the order b₁ < a₂ is no loss. The gaps, their disjoint closures and the two rays are right. A bounded test arc lies in one gap by connectedness. The rays are
  not bounded, and the exhaustion with a common bounded arc for two vectors, which also covers mixed pairs, closes this. Strong additivity at ∞ joins the rays.
- The Lean names in the remark exist, and `exists_mobius_contraction` has the ratio e⁻ⁿ, as stated. `scripts/db.py check` passes.
