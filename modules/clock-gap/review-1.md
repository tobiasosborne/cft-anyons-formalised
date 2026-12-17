# Review 1 of clock-gap

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol.
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **minor**, interface `gap`: `D` is free in the type. Put `D := ⨅ k, X k`, which is `X_m` for antitone `X` with `m > 0` and all of `F` for `m = 0`.
2. **minor**, interface `norm`: the type omits the last sentence of the statement. Add `(∀ y, ‖u y‖ = δ * ‖f‖) ∧ ‖g‖ = δ * ‖f‖ ∧ ∀ k, ‖w k‖ = δ * ‖f‖`, or drop the sentence. L7 and L14 read the head probabilities `δ²/Z` from it.
3. **minor**, interface `gap`: the statement also asserts that the smallest positive singular value is an admissible `σ`, and the form bound on the orthogonal complement of the kernel. The type has neither, so Lean would not check them. Make them outputs (⟨1⟩13 and ⟨1⟩14 prove them) or move them to the notes. The first is needed wherever this module is applied.
4. **minor**, step ⟨1⟩14: the orthonormal basis with `T^*T v_ℓ = s_ℓ² v_ℓ` is used without a source. Cite `\tref{mathlib-selfadjoint-eigenbasis}` for the self-adjoint `T^*T` and declare it as an input. The eigenvalues are nonnegative since `⟨v, T^*Tv⟩ = ‖Tv‖²`.
5. **nit**, interface notes: in L15 the head of step `k-1` stores `T_k` for `2 ≤ k ≤ N`. So `X_k` here is `T_{k+1} ⊗ W^{⊗(N-k-1)}` with `m = N-1`, and `X_m = T_N`. The notes say `X_k` is `T_k`.
6. **nit**, statement: the Lamport file has "when there is one" for the singular value and the interface has not. Use the same text in both, and one letter for the form.

## Checked

- **Statement against the sources at d907147.** The form is L7 (5) plus the branch squares. The vertex count `n + m + 1` gives `Z = 1 + (n+1)δ²` in L7 (`m = 0`), `1 + nδ²` in L10 (`n - 1` ordinary sites) and `1 + (2n-1)δ²` in L14 and L15 (`n - 1` sites, `m = n - 1`). The branch rows match L14 §2 and L15 (1), where `λ_2 = δ` is the edge `w_1 - δf` and `J_k` is the inclusion `X_{k-1} ⊆ X_{k-2}`. The constant is `≥ c δ²/(n+m+1)²`, which is L7 (6) and gives `c N^{-6}` at `δ = N^{-2}`. The kernel gives `jg = δ if`. The step to `q = z` is L7 (3), which the module leaves to the consumer, and so are illegal words.
- **Compatibility hypothesis.** It says that `\projon{D}` preserves `K = \{f : if ∈ ran j\}`, equivalently that the projections onto `D` and `K` commute. This is what L15 uses in "the projection commutes with the central comparison". There `D` is a spin subspace and `i, j` act on the other factor, so it holds. It cannot be dropped. For `K` a line and `D` a line at angle `t` to it, the kernel is zero and the smallest eigenvalue is proportional to `t²`: the ratio to the claimed constant is 6.4, 0.26, 0.010 and 0.0004 at `t = 0.5, 0.1, 0.02, 0.004`.
- **⟨1⟩1 to ⟨1⟩3.** Re-derived, with `n = 1`, `m = 0` and `G = 0`.
- **⟨1⟩4 to ⟨1⟩12.** Re-derived every constant: `n + 1` edges on the main path, `(r+1)a` for the projection step through `w_m ∈ D`, `(2r+1)a` and `(2r+2)a` for the entries, `L + 1 ≤ 2L` entries, and `8(1+r)²L²/δ²` in total. The nesting is used only for `D ⊆ X_k`.
- **⟨1⟩13, ⟨1⟩14.** Re-derived. The zero comparison map is covered.
- **Numerics.** 500 random complex instances with spaces `F ⊗ S`, partially overlapping ranges of `i` and `j`, a nested branch of spin subspaces shrinking down to dimension 0, `n ≤ 5`, `m ≤ 5`, `δ ∈ {1, 0.5, 0.1}` and `σ` the smallest positive singular value. The smallest positive eigenvalue is at least 12 times the constant, and the kernel dimension is always that of `D ∩ K`. With `n` up to 64 and `m = n - 1` or `n`, the ratio stays bounded, so the power of `n + m + 1` is right.
- **Lean types.** `gap` elaborates with `clockForm` and `D` as parameters, and the conditions of `kernel` elaborate. `kernel` says `∀ k, f ∈ X k` for `f ∈ D`, equivalent by antitonicity and vacuous at `m = 0`. The `Fin` indices start at 0. The written-out form must keep `u_0 - δ if` and `u_{n-1} - jg` as separate squares when `n = 1`.
