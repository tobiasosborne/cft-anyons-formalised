# The probe after `centre-averaging`: design of `probe-seam` and `probe-kernel`
By *site*, 2026-12-22, a design note. **Not reviewed**, not a proof. The statements that count are in the two `module.toml`.
The advisor approved the two modules in place of G2 to G5, and the rows `K` as parameters of L2.

## Result in three lines
1. No separate probe chart is needed. The chart at a listed source (L2) can be written once for arbitrary `i₀, j₀`. The probe enters it at two rows
   only, emission next to the mark and emission across the seam, and both are one lemma each (`pair_emit`, `pair_wrap`).
2. The seam part follows from `one-mark-rotation.step` and `.covariance`. No new bend calculation and no phase appears.
3. `hi`, `hz`, `hq` of selector-assembly.heat are corollaries of `centre-averaging.test` and of the fields `simple`, `ne_zero`, `disjoint` of D6.
So G2, G3, G4, G5 shrink to two modules, `probe-seam` and `probe-kernel`, and to parameters `i₀, j₀` in L2.

## Module `probe-seam`
**Data.** One block object `X` with a standard solution, a mark letter `β₀ : b → X`, a mark letter `β : A → X`, a moving letter `γ : c → X`, unit
letters `v_i`. Later `A = b ⊗ c'`. No site and no isometry are needed for the transitions.
**Word.** `pairWord β γ v M y w = β ⊗ markWord γ v M y w : A ⊗ c → X^{M+1}`: mark at cell 0, moving letter at cell `y+1`. Other mark positions are `U^j` of
this one, so they need no definition.
**Outputs.** `T` is an operator on two cells, and `T_[l]` its arc operator on the ring with `N = M+2` cells.
- `inner`: product of two pair words is `(β₁†β) ⊗ (γ₁†γ)` if the positions and the unit letters agree, else 0.
- `emit`: if `T(β₀ ⊗ v_r) = (β ⊗ γ)K` with `K : b → A ⊗ c`, then `T_[0]` sends `markWord β₀ 0 w ∘ g`, `w_1 = r`, to `pairWord 0 ∘ (K g)`.
- `step`: if `T(γ ⊗ v_r) = v_l ⊗ γ`, then `T_[y+1]` moves the letter from `y` to `y+1`, leaves `l` behind and does not touch `u : a → A ⊗ c`.
- `wrap`: if `T(v_l ⊗ β₀) = (γ ⊗ β)K` with `K : b → c ⊗ A`, then `T_[M+1]` sends `markWord β₀ 0 w ∘ g`, `w_{M+1} = l`, to
  `pairWord last ∘ L_c(K g)`, with the bend `L_c` of the *source* `z`.

With `K = probeAfter q` in `emit` and `K = probeBefore q` in `wrap` the new vectors are `probeStart z q g` and `probeReturn z q g`, by definition.

**Proof of `wrap`.** `T_[M+1] = T_[-1]` by ring-locality.periodic, and `T_[-1]f = U^{-1}(T ⊗ 1)U f`. By `one-mark-rotation.step` for `j = 0`,
`U(markWord β₀ 0 w ∘ g) = markWord β₀ 1 (w∘σ⁻¹) ∘ g`, whose cell 0 carries `v_l`. The hypothesis gives `(T ⊗ 1)(…) = (γ ⊗ β ⊗ v_{w_1} ⊗ … ⊗ v_{w_M})(K g)`.
`U^{-1}` is the bend map of one cell followed by regrouping, and `one-mark-rotation.covariance` for `S = γ : c → X` and `T = β ⊗ v…` takes the letters out:
`L_X((γ ⊗ β ⊗ v…)(K g)) = (β ⊗ v… ⊗ γ) L_c(K g)`. This is `pairWord last`. ∎
The case `N = 2` is included: the pairs (0,1) and (1,0) are different arcs. For `N = 1` there is no pair.

**Proof of the others.** `emit`: `T_[0]` acts on the first two factors, interchange. `step`: for `y+1 < N-1` the arc does not cross the cut, so `T_[y+1]` is
`1 ⊗ T ⊗ 1` (public lemma `arcOp_natCast` in `RingLocality.lean`), interchange. `inner`: interchange and one-mark-rotation.inner for the second factor.

**Positions.** The row at cell `j + l`, mark at `j`, is `U^j T_[l] U^{-j}` (`arcOp_add_start`), so all rows at mark `j` are the rows at mark 0 in the
coordinates `U^j`. The mover crosses the cut for `j ≥ 1` without any further identity. The twist appears only when the *idle* mark hops from the last
cell to cell 0 (`one-mark-rotation.seam`), as `θ` in `hhop`. Consistency `U^N` = twist of `z` is used nowhere else.

## Module `probe-kernel`
For `z, q` unitary central objects, `a` with a standard solution.
- `line`: if `End(z)` is scalar and `1_a ≠ 0`, let `f₀ = 1_a/‖1_a‖`. Then `‖f₀‖ = 1`, `i f₀ = j f₀`, and `i f = j g` implies `f = g ∈ ℂ f₀`. This is `hz`.
- `empty`: if `Hom_Z(z, q) = 0`, then `i f = j g` implies `f = g = 0`. This is `hq`.
- `gap`: `hi` with `σ = 1` is `centre-averaging.test`, nothing to add. It holds at unlisted `z` too, with kernel `Hom_Z(z, q)` of any dimension.
- `schur` (not an output: D6 has the field and T does not need it): if `End z`, `End q` are scalar and `z ≇ q`, then `Hom_Z(z, q) = 0`.

**Proof.** `line`, `empty`: `centre-averaging.test`, first half, gives `f = g = h` with `h : z → q` central. Then `simple` or `disjoint`. The identity is
central, which gives `i f₀ = j f₀`. `schur`: `h†` is central since both half-braidings are unitary. `h†h = s·1`, `hh† = t·1`. If `h ≠ 0`, then `s ≠ 0`,
since `‖h‖² ≠ 0`, and `t h = hh†h = s h`, so `t = s` and `h/√s` is an isomorphism of the centre. ∎

## What L2 should take as parameters (request to *sectors*)
1. For each trial `q`: objects `b_q`, `A_q`, `c_q`, isometries `K^+_q : b_q → A_q ⊗ c_q` and `K^-_q : b_q → c_q ⊗ A_q`. The Hamiltonian is built from these.
   Then `i₀(f) = K^+_q f` and `j₀(g) = L_{c_q}(K^-_q g)` are isometries at *every* puncture, by `bend-unitary.unitary`, and the chart is written for them.
2. (S) is the case `A = b`, `c = 1`, `K^± =` unitors. General T is `A = b ⊗ c'`, `K^+ =` probeAfter, `K^- =` probeBefore, isometries by `cup_isometry`.
3. The letters `β, γ` may depend on the payload. The transitions are linear in `T`, so sums over payloads and the squares `D†D` of rows are covered.
4. The only hypotheses about `i₀, j₀` in L2 are `hi`, `hz`, `hq`, or for the lower bound `hi` and a kernel of any dimension.

## Not done
- The chart itself, the payload spaces `S` and `Y`.
- `wrap`, `wrap_pair`, `absorb`, `emit` and `step` were tested numerically, `check_wrap.py` in this folder: pointed categories, `N = 2, 3, 4`, factor 1.
- Size, a guess: `probe-seam` 300 lines, `probe-kernel` 120, in place of 1,500 for G2 to G5.
