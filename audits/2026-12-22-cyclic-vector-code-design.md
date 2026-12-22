# Design of `cyclic-vector-code-exists` without measure theory: independent review

2026-12-22, Claude Opus 5.6, one pass, separate from the author. Object: `modules/cyclic-vector-code-exists/proposal.md` and `Draft.lean`.
Read: L38, L39 and their reviews at a19ec78, the definitions named in the task, the interfaces of the verified nets modules, and the
unmerged proposal for `reference-vacuum-copy`. Test: `scratch/review-step4/check.py`.

**Verdict: SOUND WITH REPAIRS.** No blocker, no major. I rederived the construction and every field of `CyclicVectorCode` on paper.
Four minor findings must go into the interfaces, since two of them make the circuit wrong if read literally. Not proved in Lean, except Fact B.

## Findings

| # | Grade | Place | Finding | Repair |
|---|---|---|---|---|
| 1 | minor | §3.3 `BinCircuit` | No rule says which window runs a gate. A pair of labels inside *one* parent bin lies in a window of both residue classes, so its gate would run twice. The creation gate is an involution, so it would undo itself; moves and insertions would be applied twice. | The window starting at parent p runs exactly the gates whose *left* label (2i, or 2i−2 for a move) has its place in p. |
| 2 | minor | §3.3 (1) and "too far away" | The reflection 1−\|v−w⟩⟨v−w\| is unitary only if ‖w‖ = 1, that is, if the whole support of y lies in the window. This fails for places that are too close or in the wrong order (test: defect 0.34). | Act only if each of the two labels occurs once in the window and the forward distance is between ¾·2^{−k}t_min and 1/n_k, on words where 2i+1 occurs at most once in the window. Then y lies between the two places. Identity otherwise. |
| 3 | minor | §3.2 Grids | The gates test the *new* places x′, while F_k controls ⌊x′⌋. Only h_k+ρ_{k+1} ≤ ρ_k is stated. | Add h_k ≤ 2^{−k}t_min/8. Gaps of ⌊x′⌋ lie in [61/64, 67/64]·2^{−k}·(reference gap), so every test of finding 2 passes on the code. |
| 4 | minor | §3.2, J_0 | Π_i in J_0 has no order. Unlike the gates (4) of L38, general W′W* on neighbouring cuts share a slot and need not commute. | Fix "even i, then odd i" as for Sh_k, and never use "the gates commute" from L38 §4. |
| 5 | minor | `exists_code`, `hT` | No verified module supplies T₀. | No new hypothesis is needed, see point 7. |
| 6 | nit | §3.2 alphabet | "Grid points of the bin" must mean the *offset* in the bin (as `Fin g` in the draft). With absolute places S_k is not `IsBinShift`. | Say offset. |
| 7 | nit | §3.3 lifts | x̂(c) must have *exactly* the labels and places of c in the window, no others. | Say so. |
| 8 | nit | §3.2 reference | "Subtract ξ_0" also rotates J_* and the W_i. | Take the reference cuts with ξ_0 = 0 from the start. |

## The eight points

**1. Fact A: correct.** Let g = pair(W′W_i*). New middle ⊂ old middle, since |x′−x_i|+r′ ≤ r_i. So the new data are circle cuts, and an arc that
avoids the old and new ends lies in one old core, one old middle, or one of the two strips of old middle i.
- Old middle i: g pair(W_iaW_i*) g* = pair(W′aW′*). In the left strip this is a⊗1, because the strip lies in (x′−1/8, x′−r′). That needs
  x_i−r_i ≥ x′−1/8, which follows from the hypothesis that middle i−1 is in the left shoulder of x′ (it does not follow from nesting alone).
- Core i−1 is in both left shoulders, so W′W_i* commutes with a⊗1. Core i is the mirror image.
- Middle i−1 has values in pair_{i−2,i−1}(A(J)⊗̄A(J)); J is in both left shoulders. g commutes with slot i−1 on A(J), and with slot i−2 for n ≥ 3.
- `off_finite` on each arc then gives the clauses `core` and `middle`; `IsLocallyNormalFamily.conj` gives `family`. The draft's `changeCut` has exactly these hypotheses.

**2. Error estimate: correct.** On the block (x′,y), x = ⌊x′⌋, the difference is h^{N}Πg·⊗R(−·)·Ins·fill·D(x′,x) with N = N_k,
D = F_k(x)Sh(x′,x)J_k(x) − F_k(x′)Sh(x′,x′)J_k(x′). The y-sum is 1, and Σ_{x′}h_{k+1}^{N} = 1, so ‖V_kT_k−T_{k+1}‖ ≤ sup‖D‖ with no factor in N.
- If both F ≠ 0, both terms intertwine the vacuum with a family pasted for the same (x′, ρ_{k+1}, W_{x′}). These agree on every A(I) by the
  verified `IsPasted.eqOn`. That uniqueness is an input the text does not name. Hence D intertwines, and Fact B gives ‖D‖ = ‖DΩ‖.
- If one F vanishes, D is a multiple of an isometry and again ‖D‖ = ‖DΩ‖. If both vanish, D = 0.
- DΩ is continuous on the whole torus × torus: R is strongly continuous (`IsRotationCovariant.continuous`), so are W_x and W_x*, `placePair` is
  normal, products of bounded strongly continuous families are strongly continuous, and √ of the hat is continuous for ε ≤ 1/2.

**3. Shift and isometry: correct.** J_k(x)R(u) = R(u)^{⊗}J_k(x−u), so ⊗R(−x_i)J_k(x)R(u) = ⊗R(−(x_i−u))J_k(x−u). With F_k invariant and
S_kι_x = ι_{x+1/n_k} this is T_kR(1/n_k) = S_kT_k. The sign agrees: the shift moves bin i to i+1 and W_{x+u}R(u) = (R(u)⊗R(u))W_x. Factors: Sh by
covariance; fill since R(u)Ω = Ω; W_yT_y with T_y = R(y)T₀(R(−y)⊗R(−y)); J_0 by its anchor. J_k(x) is an isometry for *every* x.

**4. Law: correct.** Fact C: split s modulo q = ε/h; each class is a hat partition of spacing ε, so the sum is q·h/ε = 1 for every real t.
1/ε need not be an integer. Hence each y-sum is 1 for any midpoint, on the grid or not. Then the x_i with i ≥ 1, then x_0.
Deviation of 2^k·gap: at most 2ε_0+Σ_{j≥1}2^jε_j ≤ 3t_min/64 < t_min/8. The child gaps are g/2±δ with \|δ\| < ε_{k+1}, so they are positive, sum to g,
and keep the order. Nothing is divided by F_k. Test to k = 8: gaps within 4.7 %, no failure of order or window.

**5. Circuit: correct with findings 1–3.** Parent isometry: the image of a one-bin letter is ⊗ over its labels of M^{−1/2}Σ_c, split between the two
children; columns are orthonormal and the matrix is a product over parents. |v⟩ and |w⟩ are orthogonal unit vectors for fixed other letters, so the
reflection exchanges them. Creation gates have different targets, and no target is a control, so they commute. Insertion at y needs only the place y and the moving
coordinate of slot 2i, *not* the right neighbour: (x_i−ρ, x_{i+1}+ρ) ⊂ (y−1/8, y+1/8). Count: creation 2, moves 2·2, insertion 2: **depth 8**. Windows of two parents
are 4 child bins: **width 4**. n_k = 8·2^k is even, so windows in one residue class are disjoint also around the circle.

**6. Lifts: correct.** The choice x̂(c) uses neither a nor the rest of the word. π_{x̂}(a) commutes with every slot whose enlarged cell misses I, so it is ρ⊗1
with ρ on the window slots. `adjoint_lift` and `norm_lift_le` hold because π_{x̂} is a star representation. One bin of margin exceeds gap+ρ_k, so two suffice.

**7. Hypotheses.** Used: strong additivity, irreducibility, separability, rotations, transitions at 0, existence of pasted representations, T₀, the vacuum copy.
L38 §1 assumes all of them or their sources. The reference copy is enough: take m = 18 equal cuts, gaps 1/18 < 1/16. `reference-vacuum-copy` (still a
proposal, not verified) gives J_* for all proper arcs, from local rigidity, inner continuity and spatial arc representations.
**T₀ follows from the last of these.** For any transition W, σ(d) = W*(d⊗1)W is a locally normal representation on I = (−1/8,1/8), so
σ(d) = VdV* for a unitary V, and T₀ = V*W* satisfies T₀(d⊗1)T₀* = d. So `hT` can be a lemma in `refinement-gates`.

**8. §3.4.** The only claim marked [P] (respreading) is right: translates of φ ∈ ℓ²(G) by distinct elements tend weakly to 0, also for vector-valued φ with a
unitary on the values. The Bernoulli figures agree with my expansion 1−BC = t²/4+O(t³). Lemma 0 in §1 is right. No other claim there was judged.

## The advisor's questions

**(a) n = 3.** Cut i−1 uses slots (i+1, i−1), cut i+1 uses (i, i+1). They share slot i+1, which the gate at cut i does not touch. For cut i−1 the gate must commute
with slot i+1 (it does) and with slot i−1 on A(J). For cut i+1 the same holds with slot i. Step (iv) is empty for middles and concerns only core i+1.
That the two neighbours share a slot plays no role, as neither is changed. For n = 2 the argument fails. The code has n ≥ 17.

**(b) Seam at label 0.** Lift x_0 to [0,1) and the others by adding the gaps. If x_0 crosses 0, *all* lifts jump by one together. `nextCut` jumps with them,
`circleTurnPoint` and W_x have period one (R(1) = 1), so `IsPasted` is the same condition. ⌊x′⌋ stays in [0,1) with x′, so both lifts are close, as Fact A needs.
The pair of cut 0 is (N−1, 0), an even gate and disjoint from the other even gates since N_k is even. Shifting *one* lift alone would break `nextCut`; the Lean text must not do it.

**(c) Uniformity and order of choices.** The bound is a supremum over a compact torus of fixed finite dimension 2N_k, hence uniform over configurations.
Order without a circle: reference data → all ε_k (rational) and ρ_k → all F_k and J_k on the torus, with no grid → D_k, which uses only stage k and ρ_{k+1} →
h_k → L_k. L_{k+1} enters only as the finer grid of x′ inside the supremum. The rate has no formula; it depends on the net.

**(d) Lifts.** x̂ depends only on the window content. If a block of T_k is nonzero, then F_k(x) ≠ 0 and x itself is a candidate, so the value 0 never occurs on
the code, and π_x(a) = π_{x̂}(a) by `off_finite`. The threshold in k depends on I and J only, not on a. The lift of 1 is a projection, not 1; no field asks for more, and L39 also uses 0.

**(e) Doubled or missing labels.** With findings 1 and 2 each gate is block diagonal in the letters it only reads, unitary or the identity on each block, and its matrix
depends only on letters in the window. So it is unitary on all of 𝒟 and supported on 4 bins. A copy of a label outside the window does not matter.

**(f) North star.** All fields hold, so `finite-spin-tower-exists` and the star are unchanged, for chiral and full input by the same rule. The dependence of h_k on
the net is of the same kind as the alphabet cutoffs of L40, which L94 already allows. L39 states more than the fields:
- The explicit error 2√p_k, and exact equality V_kT_k = T_{k+1} on good configurations. New: only ≤ 2^{−k} by choice of h_k. No consumer in L94 uses more than summability.
- One-bin spaces that depend on H alone. New: they depend on L_k, hence on the net. L94 does not claim otherwise.
- Lifts with error 2‖a‖√p_k uniformly in a. New: error 0 with a threshold uniform in a, which is stronger.
- Covariance S²V_k = V_kS_k is only in the review of L39, unused by L94. I expect it to survive with finding 1, not written out.
Upstream rows outside L94 (chiral bins, effective bins, uniform bins) use the Poisson law or p_k and would have to be redone. **The argument is new, so
`review_waived` cannot be used, and the notes of each module must say that it is not the argument of L39.**

## Not checked

The insertion step for all cuts at once beyond the slot count and the actions on cores and middles; the size estimates; claims marked [B] or [U]; the proof of
`reference-vacuum-copy`; the source rows again; any non-trivial net against all hypotheses. `Draft.lean` elaborates with three `sorry`s; `norm_of_intertwines` has
only the standard axioms. The author's scripts reproduce the quoted figures; neither they nor mine test Fact A or the intertwining.
