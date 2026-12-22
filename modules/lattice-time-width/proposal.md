# Design of lattice-time-width (L57 §4 on the actual ring)

Status: proposal, not reviewed. No interface written.
Source: cft-anyons `a19ec78`, `research/physical-time.md` (L57) §4 and its review; `neutral-ring-heat.band`.
Draft: `scratch/clock/lv/TW.lean`, over the draft of `lattice-vacuum-limit`, also on branch `t3/lattice-vacuum-limit-draft`.

**State.** The statements elaborate. `inverse_cells` is proved from `width`; `width` and `band` are `sorry`.

**Do the numbers need further conditions? No.** Only `η_k → 0` and `η_k c_k → ∞` are needed, where `c_k` is the padding of the
finite spin tower. The other two gaps are larger: the unused offsets cost `N_k = n_k R_k > c_k`, and the ring outside the band costs
`N_k^36 / 4 ≥ c_k`. With `n_k² ≤ c_k` (`spin-tower-repad.ready`) the width `1 / n_k` of L57 works.

**A shorter route than L57 §4.** The source identifies the low band exactly by a last polar step. That step needs the cutoff
energies to be small against the padding (`‖D P_k‖ ≤ √c_k`). A finite spin tower does not say this: it only gives `‖K_k‖ ≤ c_k`.
The step is not needed. On the whole band `W` of `neutral-ring-heat.band` the Hamiltonian differs from the program operator `Q` by
`ε_k` in norm, so their evolutions differ by `ε_k |t|` with `|t|` of order `η_k`. The program operator acts exactly as `D` on the
code and is at least `c_k` on its complement in the sparse space, and no gap between the two is used. So this module uses neither
`program-polar-step` nor `concrete-time-resolution`. It is not a gap in L57: the source has the stronger choice of `c_k` from L40.

## Statements

| Module | Output | Statement |
|---|---|---|
| `short-time-band` | `band` | For integrable `f` and `ρ > 0` there are `ε, S > 0` such that for one stage with an invariant band `W`, form error `ε`, code `E` with `‖W E - Λ‖ ≤ ε`, lower bounds `g` off the code and off the band, `0 < η ≤ 1` and `η g ≥ S`: the average of `e^{itB}` with the weight `f` at width `η` differs from `Λ (average of U(t)) Λ*` by at most `ρ` in operator norm. |
| `lattice-time-width` | `width` | For a lattice vacuum model with its scaling limit, `∫ f = 1`, `η_k → 0` and `η_k c_k → ∞`: `η` is a time resolution in the sense of `scaling-limit-products.averaged`. |
| | `inverse_cells` | With `n_k² ≤ c_k` this holds for `η_k = 1 / n_k`. |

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

## Consequences

With `averaged` of the other proposal: products of averages over the time `1 / n_k` of arbitrary bounded observables converge on the
physical space. The statement of L57 on the heats at inverse temperature `1 / n_k` is not included. It has the same proof with
`e^{-ηB}` for the average. The star does not need this module.
