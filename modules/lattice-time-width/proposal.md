# Design of lattice-time-width (L57 §4 on the actual ring)

Status: proposal, reviewed (`audits/2026-12-22-lattice-time-width.md`: accept with changes, no blocker or major; the changes are made).
It waits for the ruling. No interface written.
Source: cft-anyons `a19ec78`, `research/physical-time.md` (L57) §4 and its review; `neutral-ring-heat.band`.
Draft: `scratch/clock/lv/TW.lean`, over the draft of `lattice-vacuum-limit`, also on branch `t3/lattice-vacuum-limit-draft`.

**State.** The statements elaborate. `inverse_cells` is proved from `width`, and `represented` (`scratch/clock/lv/LimA.lean`) is proved, with the
standard axioms. `width` and `band` are `sorry`; the review has a paper proof of both. It also checked in Lean that late stages satisfy the
hypotheses of `neutral-ring-heat.band`, with the bound `c_k` (`scratch/clock/review-tw/`).

**Do the numbers need further conditions? No.** Only `η_k → 0` and `η_k c_k → ∞` are needed, where `c_k` is the padding of the
finite spin tower. The other two gaps are larger: the unused offsets cost `N_k = n_k R_k > c_k`, and the ring outside the band costs
`N_k^36 / 4 ≥ c_k`. With `n_k² ≤ c_k` (`spin-tower-repad.ready`) the width `1 / n_k` of L57 works.

**A shorter route than L57 §4.** The source identifies the low band exactly by a last polar step. That step needs the cutoff
energies to be small against the padding (`‖D P_k‖ ≤ √c_k`). A finite spin tower does not say this: it only gives `‖K_k‖ ≤ c_k`.
`spin-tower-repad.repad` could supply it, so the route of the source is open too, only longer. The step is not needed. On the whole band `W` of `neutral-ring-heat.band` the Hamiltonian differs from the program operator `Q` by
`ε_k` in norm, so their evolutions differ by `ε_k |t|` with `|t|` of order `η_k`. The program operator acts exactly as `D` on the
code and is at least `c_k` on its complement in the sparse space, and no gap between the two is used. So this module uses neither
`program-polar-step` nor `concrete-time-resolution`. It is not a gap in L57: the source has the stronger choice of `c_k` from L40.

## Statements

| Module | Output | Statement |
|---|---|---|
| `short-time-band` | `band` | For integrable `f` and `ρ > 0` there are `ε, S > 0` such that for one stage the following holds. `B`, `Q` are self-adjoint, the range of the isometry `W` is invariant under `B`, and `W* B W - Q` has form error `ε`. `X` is injective with `0 ≤ X ≤ 1`, `E*E` is a projection and `e^{itQ} E = E U(t)`. `‖Λ‖ ≤ 1` and `‖W E - Λ‖ ≤ ε`. `Q ≥ g` off the code, `B ≥ g` off the band, `0 < η ≤ 1`, `η g ≥ S`. Then the average of `e^{itB}` with the weight `f` at width `η` differs from `Λ (average of U(t)) Λ*` by at most `ρ` in operator norm. |
| `lattice-time-width` | `width` | For a lattice vacuum model with its scaling limit, integrable `f` with `∫ f = 1`, `η_k → 0` and `η_k c_k → ∞`: `η` is a time resolution in the sense of `scaling-limit-products.averaged`. |
| | `inverse_cells` | With `n_k² ≤ c_k` this holds for `η_k = 1 / n_k`. |
| `scaling-limit-products` | `represented` | New output of the module of the other proposal. For every time resolution of a vacuum scaling limit, `h_k` self-adjoint, `g ∈ {f, f̄}` and `ζ ∈ G`: `σ_k(∫ η_k⁻¹ g(t/η_k) e^{it h_k} dt) ζ → J J* ζ`. |

## Proofs

**`band`.** Let `F(y) = ∫ f(u) e^{iuy} du`; it tends to 0 at infinity.
1. The orthogonal complement of the band is invariant and `B ≥ g` there, so the average is at most `sup_{y ≥ S} |F(y)|`.
2. On the band `B W = W Q'` with `‖Q' - Q‖ ≤ ε`. By Duhamel the averages of `Q'` and `Q` differ by at most
   `∫ |f(u)| min(2, ε η |u|) du`.
3. `Q` reduces the range of `E`, by the intertwining at all times. On its complement step 1 applies to `Q`.
4. On the code the average of `Q` is `E (average of U) E*`. Replacing `W E` by `Λ` costs `2 ε ‖f‖₁`.

**`width`.** Apply `band` with `𝒳` the sparse prefix space, `Q` the program operator of `K_k` on it, `E = E₀ T_k`, `g = c_k` and `Λ = Λ_k`,
carried through the unitary regrouping (`clock-group-code.regroup`, `comparison`). For `x` in the sparse space with `T_k* E₀* x = 0` the
definition of the program operator and `spin-tower-repad.energy` give
`⟨x, Qx⟩ = c_k ‖E₀* x‖² + N_k (‖x‖² - ‖E₀* x‖²) ≥ c_k ‖x‖²`. As `n_k → ∞` the bounds `ε_k → 0` hold eventually. Then
`j_k Λ_k - J P_k → 0` in norm (`vector-limit.tower`) and `U(t) → 1` strongly at 0 give the limit `J J*`.

**`represented`.** On `ran j_k` it is the average on the ring, by `rep_emb`. On `(1 - j_k j_k*) ζ`, which tends to 0, its norm is at most `‖f‖₁`.

**Inputs to declare** besides those named: `sparse-program.energy`, `spin-tower-repad.norm`, `nested-block-bend`, `output-words.continuity`.
One lemma is new: the average of `e^{itB}` is `F(ηB)` for self-adjoint `B`; the private version in `ConcreteTimeResolution.lean` asks for `B ≥ 0`.

## Consequences

- With `averaged` of the other proposal: products of averages over the time `1 / n_k` of arbitrary bounded observables converge on the
  physical space.
- L57 §4 stays partly covered. Its statement on the heats at inverse temperature `1 / n_k` is not included and does not follow from the
  output `band`. The proof on the ring is the same with `e^{-ηB}`; the represented heats also need a bound at all punctures.
- `concrete-time-resolution` and `program-polar-step` stay verified but have no consumer on this line. The entry L57 of `roadmap.toml`
  should name `short-time-band` and say so.
- `2 ≤ n_0` is not needed for `width`; it is kept because `ready` supplies it.
- The star does not need this module.
