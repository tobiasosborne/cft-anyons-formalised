# The ring Hamiltonian with charged letters

Draft of tranche L2 of `briefs/l68.md`, 2026-12-22. Lean: `Hamiltonian.lean` in this folder. It elaborates; the main statements have no proof yet. **Nothing here is proved** except where it says so. One independent reader (Sol) accepted the definition and every statement, by hand: `review-3.md`; its minor findings are worked in.

## 1. What it is
A ring of `N = nR` cells, each with the same object `X`, round a puncture `z`. States are the morphisms `a → X^{⊗N}`, `a` the underlying object of `z`. The Hamiltonian is one sum over the cells,

    H_z  =  Σ_j ( cell term at j  +  bond term at j, j+1 ),

with the last bond across the seam. The terms are fixed endomorphisms of `X` and `X ⊗ X`. They do not contain `z`. The puncture enters only through the half-braiding with which the ring is turned (`arcOp`).

**Data.** A finite list `Q` of trials. For each `q ∈ Q`:
- three objects: the mark `b_q`, the swept mark `A_q` (the mark while its probe is away), the probe `c_q`;
- two isometries: `K⁺_q : b_q → A_q ⊗ c_q` sends the probe out to the right, `K⁻_q : b_q → c_q ⊗ A_q` takes it back from the left;
- a phase `p_q` and a self-adjoint `K_q` on the spin words, the energy to be programmed.

**Letters.** A letter is a clock letter with data registers, as in L94 (`UnitChart.Letter`), but its trial is a label `q ∈ Q`. It is an isometry `v : (object) → X`, and different letters have orthogonal ranges.

| Clock letter | Meaning | Object |
|---|---|---|
| `B⁰_q`, `B¹_q`, `P_q` | idle mark, finished mark, mark that collects the data | `b_q` |
| `A_q` | swept mark | `A_q` |
| `H_q` | head of the sweep | `c_q` |
| `R`, `L_q`, `D_{q,i}`, `G_{q,i}` | ready, passed, collected, collecting head | unit |

## 2. The terms
`s = N²`, `δ = 1/s`, `Z = 1 + (2N − 1)δ²`. The weights are those of L94 (`clockSiteTerm`, `clockBondTerm`).

| Where | Term | Weight | What it does |
|---|---|---|---|
| cell | `1 − Σ_l v_l v_l†` | `s⁵⁴` | a cell must carry a letter |
| cell | `(2 − s⁻¹) Σ_{marks l} v_l v_l†` | `s²⁰` | cost of a mark |
| cell | `−(2(1 − Z⁻¹) − s⁻¹)/N` | `s²⁰` | constant |
| cell `t` | `Σ_q Σ_{x,y} (Z/δ²)⟨Sʲy, K̂_q Sʲx⟩ v_{G,q,y} v_{G,q,x}†`, `G` the final collecting head, `j = t + 1`, `S` the shift by one cell | 1 | the energy of the data. The only place where the cell `t` matters: `Sʲ` puts the data back in their order on the ring. `K̂_q = programOnData K_q` acts on all data words: `K_q` on the spins at the offset 0, `N` on the rest of the sparse code, 0 off it |
| bond | projection onto pairs of letters that are not allowed next to each other | `s⁵⁴` | the word is a clock word |
| bond | `Σ_μ Σ_x r_{μ,x}† r_{μ,x}` over the five kinds of moves `μ` and the data `x` | `s⁵⁴` | ties the words of one sweep |
| bond | `−Σ_q (p_q h_q + h.c.)`, `h_q` moves the idle mark one cell on | `s²⁰` | mark wave |

The row `r_{μ,x}` of a move takes the component of a state on the letters after the move, with the same data, minus `w_μ` times the component on the letters before it, carried over by the isometry of the move:

| Move | Letters | Isometry of the objects | `w_μ` |
|---|---|---|---|
| emit | `B⁰_q R → A_q H_q` | `K⁺_q` | `δ` |
| carry | `H_q R → L_q H_q` | unitors | 1 |
| absorb | `L_q B¹_q → H_q A_q` | `K⁻_q` | 1 |
| collect | `B⁰_q R → P_q G_{q,1}` | identity | `δ` |
| extend | `G_{q,i} R → D_{q,i} G_{q,i+1}` | identity | 1 |

So the probe leaves the mark on its right, goes round the ring, arrives on its left and is compared there with `K⁻_q`. On the way it crosses the cut, and there the half-braiding of `z` acts. Lean: `ClockMove`, `TrialObjects`, `violationGate`, `moveRowGate`, `hopGate`, `sectorProgramGate`, `sectorCellTerm`, `sectorBondTerm`, `Center.sectorHamiltonian`.

## 3. The test of a puncture
On `f : a → b_q` put `i_q(f) = K⁺_q f` and `j_q(g) = L(K⁻_q g)`, `L` the bend map of `z`. A trial accepts `z` where `i_q f = j_q g`. Two hypotheses, taken word for word from `selector-assembly.heat`:
- `HasGap z σ`: for all `f, g` there are `f', g'` with `i f' = j g'` and `σ²(‖f − f'‖² + ‖g − g'‖²) ≤ ‖i f − j g‖²`. The space of solutions may have any dimension.
- `Selects z q₀ f₀`: `‖f₀‖ = 1`, the solutions of `q₀` are the line of `f₀`, and every other trial has only the solution `f = g = 0`.

**Instances.** (a) *Probe.* For a list `ζ` of punctures and a dimension-weighted probe `κ` on `c`: `b_s = Fζ_s`, `A_s = b_s ⊗ c'`, `c_s = c`, `K^±` the two probe cups. Then `HasGap` holds with `σ = 1` at every puncture (`centre-averaging.test`, verified), and `Selects` at `ζ_s` for a twist matching (`probe-kernel`, accepted). Lean: `probeTrials`, `probeTrials_matching`. (b) *Simple form (S).* `A = b`, `c = 1`, `K^±` unitors.

`g` is determined by `f`, because `j_q` is isometric.

The half-braiding of a listed `ζ_s` occurs in the Hamiltonian, in `K⁻_s`. That is the list, not the puncture of the ring: all `ζ_s` stand in one Hamiltonian, whatever `z` is.

The energies are put in, too: the final head carries the whole matrix of the truncated energy `K_q` (program gate). They are not derived from the category.

## 4. The comparison
`D_q : (spin words) → (ring at z)` for `f : a → b_q`: a spin word goes to `N^{-1/2} Σ_j p_q^j` (idle word with the mark `B⁰_q f` in the cell `j` and the spins at the offset 0 of each bin). At `ζ_s` take `p_s = e^{−2πi spin_s / N}`, so that `p_s^N` is the scalar `inverseTwist` of `ζ_s`. That `inverseTwist` is the inverse of the ribbon twist is not used and not proved in the library. Lean: `Center.sectorComparison`.

## 5. Main statements
Common hypotheses: `X`, `c_q`, `a` have standard solutions, the half-braiding of `z` is unitary, the letters are orthonormal, `|p_q| = 1`, `K_q` is self-adjoint with `‖K_q‖ < N`, `n, R ≥ 2`, `N ≥ N₀`.

| Lean | Where | Statement | `N₀` depends on |
|---|---|---|---|
| `sectorTerms_selfAdjoint` | | both terms are self-adjoint | |
| `sectorHamiltonian_period` | every `z` | `H_z` commutes with the turn by one bin, if every `K_q` does | |
| `sectorHamiltonian_member` | all `z` at once | one self-adjoint element of the natural family algebra has all `H_z` as its diagonal blocks | |
| `sectorHamiltonian_lower` | every `z` with `HasGap z σ` | `H_z ≥ −(c₀ + ε)` if all `K_q ≥ −c₀`, `c₀ ≥ 0` | `σ, c₀, ε` |
| `sectorComparison_rotation` | `p_q^N = ` inverse twist of `z` | `D†D = 1`, `U^R D = p_q^{−R} D S`, `S` the shift by one bin | |
| `sectorHamiltonian_heat` | `Selects z q₀ f₀`, `p_{q₀}^N = ` inverse twist | `‖e^{−tH_z} − D e^{−tK_{q₀}} D†‖₁ ≤ ε` if `K_{q₀} ≥ −c₀`, `tr e^{−tK_{q₀}/2} ≤ M`, `dⁿ ≤ N`, `log dim(ring) ≤ N²` | `σ, t, c₀, M, ε` |
| `sectorHamiltonian_evolution` | the same | `‖e^{itH_z}D − D e^{itK_{q₀}}‖ ≤ ε` for `|t| ≤ T₀` | `σ, T₀, ε` |
| `sectorHamiltonian_band` | the same | an `H_z`-invariant copy of the sparse code near `D`, energies those of the program up to `ε`, floor `N³⁶/4` on the complement | `σ, ε` |

`p_{q₀}^{−R} = e^{2πi spin/n}` in `sectorComparison_rotation` is the phase of the turn by one bin: the full turn of the ring at `ζ_s` is `e^{2πi spin}`.

## 6. What is not claimed
- Nothing at a puncture without `HasGap`. With the probe there is none.
- At a puncture that no trial accepts only the lower bound. At one that is accepted by several trials, or with a kernel of higher dimension, also only the lower bound.
- That such letters exist: that is the module `charged-letters` (every object embeds in a power of the site).
- Nothing about fusion or braiding of the sectors. The trials are independent of each other.
- `Q = Unit` with unit objects, canonical unitors for `K^±`, `p = 1` and the same data operator gives back `clockHamiltonian` of L94. Checked by hand by the reader, not in Lean.
- No refinement of the rings: a sector limit needs the stage isometries and the common embeddings of the observables (L3).

## 7. Plan of the proof
1. `sector-clock-local`: self-adjoint terms, the projections of the unused part commute with `H`, `H ≥ s⁵⁴/2` there, period, member. For `member` with blocks of zero sites (`m = 0`) every gate is a scalar; treat that case apart, since the lemma on blocks assumes `N m ≠ 0`.
2. `sector-clock-words` (from `object-words`): on the part where every cell carries a letter `H` is `s⁵⁴C + s²⁰(G − b) + B` on `⊕_w Hom(a, object of w) ⊗ (data of w)`, in the form of `selector-assembly`.
3. `sector-clock-chart` (from `probe-seam`, `one-mark-rotation`): the path chart of every trial at every `z`, with `i₀ = i_q`, `j₀ = j_q`, and the hop across the seam with the twist.
4. `sector-lower-bound`: `kernel-multiplicity-bound.uniform` and 1.
5. `sector-word-limit`: `selector-assembly`, `selector-band` with their own constants at `s = N²`. `sparse-selector-limit` does not fit: it asks `N + log(2 + dim) ≤ s`.
6. The comparison: isometry and rotation are the outputs site_isometry and site_rotation of *star*'s module `charged-group-code`.
