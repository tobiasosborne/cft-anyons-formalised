# Review 1 of tensor-implementers
Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, `module.toml`, notes: the sketch of `continuous` speaks of "two orthogonal vectors" and "H ≠ 0". The proof of ⟨1⟩6 treats every
   vector at once with the sign s, and covers the zero space. Let the notes describe that argument.
2. **nit**, for the Lean prover, ⟨1⟩1 to ⟨1⟩3: `conj_mem_vonNeumannTensor` is ⟨1⟩1 as stated. For ⟨2⟩2 and ⟨2⟩3 of ⟨1⟩2 apply it to `star (U g)`
   and `star (V g)` and rewrite with `HilbertTensor.star_map`. For ⟨1⟩3 use `map_one_right_mem_vonNeumannTensor` and
   `map_one_left_mem_vonNeumannTensor`.

No blocker, no major, no minor.
## Checked
There is no upstream row (goal G9), so the statement was judged on its own and against the database.

**Statement.** Both outputs are true as stated.
- The Lean types in `TensorImplementers.lean` of the worktree product-cylinder are those of the interface and say the same as the text.
  W is any family of unitaries with W(g) = U(g) ⊗ V(g). `CircleNet.tensor` is A(I) ⊗ B(I) as a bicommutant, with the product vacuum, as in
  `tensor-net`. D1 is an equality of sets, D2 has the closure of the moved points, and D3 has a phase that may depend on the pair.
- `continuous` puts no multiplicativity on U or V, and the proof uses none.
- The input `smooth-projective-continuity.iff` is verified. It is an equivalence for any map to unitaries on any complex Hilbert space,
  without a hypothesis on dimension or separability. So it applies to U, V and W.

**main.** Re-derived.
- ⟨1⟩1: w(a⊗1)w* = uau*⊗1 needs vv* = 1, and D commutes with wXw* if and only if w*Dw commutes with X. The direction is right: D is taken
  in the commutant of the generators of the target.
- ⟨1⟩2: both inclusions are proved. The second uses u*, v* and the equality in D1, not only an inclusion.
- ⟨1⟩3, ⟨1⟩4: W(g) is a product of two generators, and the phase is xy. The case g = 1, with no moved points, needs nothing special.

**The phase argument, ⟨1⟩6.** Re-derived, and this is the step that needs an idea.
- z_k = c̄/|c| gives z_k c = |c|, with c conjugate linear in u ξ₀, as the convention for the inner product requires.
- The four terms of ⟨u(ξ+sξ₀), v_k(ξ+sξ₀)⟩ are right, s² = 1, and ‖ξ+sξ₀‖² = r + β with β = 1 + 2s Re⟨ξ₀,ξ⟩.
- β ≥ 1 is what makes the division in ⟨2⟩9 possible. With s = 1 only, β could be 0 and Re a_k would not be determined.
- ((r+β)² − r² − β²)/(2β) = r. Then ‖v_kξ − uξ‖² = 2r − 2 Re a_k → 0.
- z_k is chosen once, before ξ. So the convergence is strong with one sequence of phases, as ⟨1⟩7 needs.
- Checked numerically for random unitaries in dimensions 1, 2 and 5: the identities hold and z_k u_k → u as u_k → u up to random phases.

**Products and conclusion, ⟨1⟩7 and ⟨1⟩8.** The telescoping and the density argument are right (2ε/3 + ε/3, norms at most 1). The same lifts
f_k, f_∞ serve U, V and W, because the condition of the input does not mention the Hilbert space.

**Degenerate cases.** For H = 0 or K = 0 the tensor product is 0. `continuous` holds, by ⟨2⟩1 of ⟨1⟩6 with z_k = 1. `main` is empty there,
since a net has a vacuum of norm one. For a space of dimension one ⟨1⟩6 reduces to the choice of the phase.

**Bookkeeping.** Every cited definition is declared, and every declared definition is cited. `db.py check` reports only that the
generated files are stale, which is why `\TensorNet` is not yet in `tex/macros.tex`. The prose has the same argument as the Lamport proof.
No Lean was built.
