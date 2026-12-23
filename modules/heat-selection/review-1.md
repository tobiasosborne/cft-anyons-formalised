# Review 1 of heat-selection

Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6 (high). 2026-12-23.

Verdict: ACCEPT

## Findings

1. **nit**, ⟨1⟩4 ⟨2⟩2 and prose, "Energies and weights": the bracket "[input not yet declared in the interface]" is
   out of date. `mathlib-trace-orthonormal-basis` is now an input of `module.toml` and is blessed. Delete both brackets
   before the module is accepted, since acceptance locks the Lamport proof by hash.
2. **nit**, docstring of `exists_subseq_heatLimit` in `HeatSelection.lean`: it says "`E 0 = 0`". The theorem says
   `∃ k, E k = 0`, and `0 ∈ S` is not part of the statement. Write "one energy is zero".

## Checked

**Statement.**
- It is ⟨1⟩1 of L83.3, with the Hamiltonians already shifted to minimum zero. The source bound is a supremum over all
  `n`, as here. `D` appears only through its eigenvalues `E_k` and the heats `X δ_k = e^{-tE_k} δ_k`. A nonzero limit
  space and a ground vector are the clause that some `E_k = 0`.
- `heat-selection.subsequence` in `module.toml` and the Lean statement in the worktree agree up to white space. In Lean
  `φ, S, E, j, J` are quantified before `t`, as clause (c) and the last line of the statement require. `P.emb = j` and
  `P.limitEmb = J` fix the isometries for all `t`.
- Degenerate cases: `K_n = 0` is excluded by the ground vector. All `K_n` one-dimensional gives `S = {0}`. With one
  ground state and `N` levels of weight `1/N`, the trace is 2 and `S = {0}`. The trace norm of the difference is then
  `N^{1-s}`, `s = t/β`. It is 1 for all `N` at `t = β` and tends to 0 for `t > β`, so the strict inequality is needed.

**Points named in the task.**
- Order of the choices: the diagonal argument has `φ(n) ∈ A_n ⊆ A_k` for `n ≥ k`, so convergence holds at every fixed
  index `k` along one `φ`. The weights are ordered at each stage before the subsequence is taken.
- Tail: `(k+1) w_{n,k} ≤ Σ_{i≤k} w_{n,i} ≤ Z` uses the order of the weights and holds also for `k ≥ N_n`. The bound
  `w_k ≤ Z/(k+1)` passes to the limit at each index, so the same summable `d_k = (Z/(k+1))^s` dominates the stage and
  the limit. That gives `‖X‖₁ < ∞` and `Σ_k |c_{n,k}| → 0`. This replaces the tail estimate of the source correctly.
- Independence of `t`: `φ`, `S`, `E`, `j`, `J` come from the weights at `β` alone. Only `s`, `d_k` and `X` depend on `t`.
- Lowest energy: `λ_{n,0} = 0` follows from the ground vector and injectivity of a diagonal operator without zero
  entries. Then `w_{n,0} = 1` at every stage, `w_0 = 1`, `0 ∈ S` and `E_0 = 0`.
- Padding and infinite limit energy: for `k ≥ N_{φ(n)}` and for `k ∉ S` both the operator and the weight vanish on
  `δ_k`, with `0^s = 0`. So `D_n δ_k = c_{n,k} δ_k` at every `k`, and continuity of `x ↦ x^s` at 0 covers `w_k = 0`.
- Clauses of `heat-limit`: I compared ⟨1⟩8 with the fields of the Lean structure. Positivity, the bound by one and
  injectivity at the stages and in the limit, both isometries, finite trace norm of the limit and convergence are all
  proved. The sandwich `j X j*` is the one of the definition.

**Diagonal operators, ⟨1⟩1.** Re-derived (i)–(iv) for a basis of any size. In (iv) the factor of `|a_i|` is at most
`½ + ½` by Bessel, which bounds every testing sum of `extended-trace-norm`, so no trace class theory is used.
