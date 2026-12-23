# G8: the common vacuum theorem without a clock

*limit*, 2026-12-23, evening. State when the day was wound down, and the next steps. The status of each module is in
its `module.toml`; if this file and the module disagree, the module is right.

## The statement

`staticUniformInverse` is the same theorem as `uniformInverse_completelyRational` with static Hamiltonians: no clock and
no history state. Always say with it: the energies come from the supplied net, the couplings grow, and nothing selects an
interaction from the category. **It is not proved in Lean.**

**A sentence that was wrong.** "Every local term contains all of the supplied energy K_k" is false. Only the terms at the
two ends of a group of R_k blocks contain it, the others are a penalty, a hopping and a constant. The right words are in the
statement of `static-uniform-inverse`. The Lean docstring of the headline takes them from there.

## Order of the modules

| Module | Rests on | Branch of the Lean proof |
|---|---|---|
| `bottom-band`, `band-heat`, `band-composition`, `static-schedule`, `static-stage-tower`, `static-clauses`, `static-chain`, `link-interaction`, `static-ring-code` | | verified on main |
| `static-ring-local` | static-ring-code | not started |
| `static-spin-band` | link-interaction, static-chain, band-composition, band-heat | not started |
| `static-site-hamiltonian` | the three modules above | not started; skeleton `lean/CftAnyons/StaticSiteAssemblyDraft.lean` and the statements `StaticSiteHamiltonianDraft.lean` in commit ea53e863 of `t3/static-site-hamiltonian`, no longer at its head |
| `static-vacuum-limit` | static-site-hamiltonian | `t3/static-vacuum-limit-lean`, one `sorry`: the statement of static-site-hamiltonian |
| `static-uniform-inverse` | static-vacuum-limit, static-clauses | not started; draft at the end of `StaticDraft.lean` on `t3/static-ring` |

All paper proofs have one review by a fresh Opus, or a waiver, and no finding was a blocker or a major.

## Next steps

1. `static-ring-local`. Its only new input, `static-ring-code.terms`, is on main.
2. `static-spin-band`: 14 steps, no categories. It can run beside 1, all its inputs are on
   main. The provers of `link-interaction` and `static-chain` know them best.
3. `static-site-hamiltonian`: an assembly. The skeleton lists the open places: the thresholds, the numerical bounds, the
   transport by the regrouping and the ground vector.
4. `static-vacuum-limit`: delete `StaticSiteHamiltonianDraft.lean`, import the real module, run the gate.
5. `static-uniform-inverse`: the proof is short. Take the words of the docstring from the interface.
6. Then remove the worktree and the branch `t3/static-ring`. They hold only drafts, but keep them until step 5 is done.

Do not count G8 as done before `static-vacuum-limit` is verified. Until then no net is known in Lean to satisfy
`IsStaticallyRealised`.

**Before a merge** compare the names of new public lemmas with main. Two provers working side by side wrote the same helper lemma
under the same name, each branch passed its own check, and only the gate found the clash.

## Not claimed

Heats at times 1/n_k, Gibbs correlations, sectors at the punctures, the summable distances of A22.1, all of A22.2, and the
covariance of the code (A21).
