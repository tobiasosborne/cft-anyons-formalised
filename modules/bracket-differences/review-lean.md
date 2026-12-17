# Lean review of bracket-differences and the local mode system
Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high). 2026-12-17. Branch `t3/formalize-local-mode-lifts`, commit 5d2131d.
Verdict: PASS, for the module and for the definitions.

## Semantics of the outputs
Each interface type, typed out verbatim, is proved by the corresponding theorem.

- `adjoint`: for a nontrivial filter, `⟪L s (-m) η, ξ⟫ = ⟪η, L s m ξ⟫` on the domain, in the inner product of the limit
  space. Agrees.
- `bracket_forms`: `⟪lift i η, ⁅mode i s m, mode i s' n⁆ (lift i ξ)⟫ → ⟪η, ⁅L s m, L s' n⁆ ξ⟫`, for any filter, all
  chiralities and all `m`, `n`. Agrees.
- `fourth_diff`: for a nontrivial filter, the fourth forward difference in `m ∈ ℤ` of `⁅L s m, L s (k - m)⁆` and of
  `⁅L s m, L (-s) (m - k)⁆` vanishes at every `m`, as an element of `Module.End ℂ M.dom`. Agrees. All subtractions are
  in `ℤ`, and `-s` is the opposite unit.

Brackets: all of them are `Ring.instBracket`, so `⁅x, y⁆ = x * y - y * x`. `bracket_forms` with both commutators
written out as compositions, and the first half of `fourth_diff` with products, are proved by the same terms.
`(LieRing.ofAssociativeRing).toBracket = Ring.instBracket` holds by `rfl` at instance transparency. In a file with
`attribute [local instance] LieRing.ofAssociativeRing`, the output `fourth_diff` gives the hypothesis `hΔ` of
`ward-cubic.same` and `ward-cubic.mixed` without conversion, and `rw` finds it. Both applications were checked for
`A = Module.End ℂ M.dom`.

## Semantics of the definitions
- `local-mode-system`, `LocalModeSystem`: agrees.
  - At every stage: `N i ≥ 1`, the densities are self-adjoint, `‖density i s j‖ ≤ C * N i`, and `a i s` is real.
    `R` and `C > 0` do not depend on the stage.
  - Eventually along `l`: `2 * R < N i`, and commutator range at most `R` for all four pairs of chiralities.
  - `N → ∞` along `l`. The stages and the limit space are complete, and the domain is dense.
  - The modes converge for every `s`, `m` and `ξ`, with one family of lifts, chosen before `s` and `m`. The limit
    modes are linear maps of the domain into itself.
  - The filter may be trivial. The database says the same, and the outputs that need it assume `[l.NeBot]`.
- `local-mode-domain`, `LocalModeSystem.dom`: the domain of the lifts, as an `abbrev`. Agrees.
- `stage-mode`, `LocalModeSystem.mode`: the lattice mode of `(density i s, s, a i s)` at `m`, as an `abbrev`. Agrees.
- `smeared-bracket`, `LocalModeSystem.smearedBracket`: agrees. It was checked against the formula with
  `exp (2πi / N) ^ (s * (j - k))` and the commutator written out. `g` is evaluated at `k / N`, the point of the second
  site, and `ZMod.toAddCircle` sends `k` to `k / N` modulo 1.
- `coarsely-local`, `LocalModeSystem.CoarselyLocal`: agrees.
  - Order of quantifiers: the closed set `I ≠ univ` and the approximants `B` come first, and "eventually in `i`" stands
    outside "for all `s` and `j`".
  - The bound on `‖B i‖` is over all stages. Both strong limits, of `J B Λ` and of `J B* Λ`, are there, with `Λ = J*`.
  - `B i` commutes with `density i s j` when no site `k` with `|j - k| ≤ R` has `k / N i` in `I`. The distance is
    `(j - k).valMinAbs.natAbs`, as in `CommRange`, and `≤ R` is the complement of the strict inequality there.
  - The source takes a proper closed arc. The database takes any proper closed set, which is weaker as a hypothesis.

The output types of local-average-limit and virasoro-limit that mention these definitions elaborate, as does the limit
in central-charge-diagnostic.`commutators`.

Not vacuous: in a scratch file, `H i = 𝓗 = ℂ` along `atTop` on `ℕ`, `J i = id`, `N i = i + 1`, `R = C = 1`, all
densities `1` and `a i s = 3 - N i` form a local mode system with `L s 0 = 3` and `L s m = 0` for `m ≠ 0`. The operator
`1` is coarsely local in every local mode system, with `I = ∅`. This example has zero brackets. It shows that the
hypotheses are consistent, and it does not show a system with nonzero central charge.

## Refactored
- The file-wide `attribute [local instance] LieRing.ofAssociativeRing` is gone from `Defs/LocalModeSystem.lean` and
  `Results/Limits/BracketDifferences.lean`. `smearedBracket` and the outputs now use `Ring.instBracket`, like `CommRange`
  and `local-commutator-bound`. The meaning is the same.
- `stdAddChar_star` follows from Mathlib's `AddChar.map_neg_eq_conj`.
- The proof of `fwdDiff_four_bracket_eq_zero` states its goal `⟪x, x⟫ = 0` in place of a `change`.

## Left as is, with the reason
- `smearedBracket` and `CoarselyLocal` have no API lemmas yet. The modules that use them will show which are needed.
- No output type in `module.toml` needs new wording.
