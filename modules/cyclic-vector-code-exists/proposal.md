# `cyclic-vector-code-exists` (L39) without measure theory: proposal to the advisor

Design note, 2026-12-22. Checked by an independent reader, `audits/2026-12-22-cyclic-vector-code-design.md`: SOUND WITH REPAIRS, no blocker, no
major. The repairs R1–R9 are in §3.5 and **take precedence over the text of §§3.2–3.3**. Not decided by the advisor. Not proved in Lean except the one lemma marked so.
[P] = proved on paper here. [B] = believed, not written out. [U] = undecided. Source: L39, L38 §§3–4 and their reviews at
a19ec78. Files: `Draft.lean` in this folder (drafts, they elaborate; three `sorry`s), `grid_law.py`, `toy_code.py`.

**Result.** There is a route with finite sums only: finite grids, a *fixed number* of labelled cuts, continuous wave
functions sampled on the grid. It gives every field of `CyclicVectorCode` as it stands. No Poisson law, no bad event,
no direct integral, no Borel choice. It is a **changed argument**, not L39, so it needs the advisor's ruling.
I found no gap in L39 or L38 §4; I read them for this design and did not re-review them.

## 1. What the consumers need

`finite-spin-tower-exists` uses every field, but `code k` only through the finite-rank operator `code k ∘ P k`.

| Field | Used as | Possible weakening (each one **needs the advisor**) |
|---|---|---|
| `shift_comp_code` | exact, in `covariant-polar-code` | ‖S_kT_k − T_kR(1/n_k)‖ ≤ δ_k with Σ n_kδ_k < ∞; Lemma 0 repairs it |
| `adjoint_comp_code` | exact, and for `0 < d k` | approximate isometry with summable error (polar part) |
| `summable` | in `finite-code-comparison` | Σ‖(V_kT_k − T_{k+1})P_k‖ < ∞ for given finite-rank P_k with P_{k+1}P_k = P_k |
| `tendsto_lift` | in `full-output-lifts` | strong convergence on each vector [B] |
| `n_succ` | copied to the tower, used by the assembly | none worth having |
| starting stage | not used | already free: `n 0` is arbitrary |

**Lemma 0 [P].** Let S^n = 1, R^n = 1 be unitary, T an isometry, ‖ST − TR‖ ≤ δ and η = (n−1)δ/2 < 1. Then
T′ = n⁻¹Σ_{j<n} S^jTR^{−j} satisfies ST′ = T′R exactly and ‖T′ − T‖ ≤ η, since ‖S^jTR^{−j} − T‖ ≤ jδ. So T′*T′ ≥ (1−η)²,
it commutes with R, and T″ = T′(T′*T′)^{−1/2} is an isometry with ST″ = T″R and ‖T″ − T‖ ≤ 2η.

**Recommendation: weaken nothing.** §3 gives all fields exactly. The table is only a reserve. The statement is
`Nonempty (CyclicVectorCode A R)` from: strong additivity, irreducibility, separable H, rotations, transitions at centre 0
for small radii, existence of pasted representations, the absorbing unitary T₀, one reference vacuum copy (`exists_code`).

## 2. The route of the source

Searched in `lean/.lake/packages/mathlib`: no hit for point processes, direct integrals or decomposable operators.

| Piece | Mathlib v4.36 / library | Missing | Lines (guess) |
|---|---|---|---|
| configurations on a bin, Poisson law | `poissonMeasure` (on ℕ), `setBernoulli`, `Measure.pi` | law on ⨆_r simplex_r, colours, sorting | 800–1500 |
| splitting a bin, adjoining a colour | `measurePreserving_piEquivPiSubtypeProd` | the measure isomorphism config(bin) ≅ config(left) × config(right) | 600–1200 |
| void probability, event E, p_k | `poisson-tail`, `bad-event-bound` | union bound, Pr(E) > 0, conditioning | 400–800 |
| sections with fibre H^{⊗r}, r varying | `MeasureTheory.L2` inner product, `lp` sums | one-bin space, L²(μ×ν, E⊗̂F) ≅ L²(μ,E)⊗̂L²(ν,F), n-fold product, Hilbert basis of words | 2000–3500 |
| decomposable unitaries | our `LpPointwiseIsometry` (constant fibre) | varying fibre, products over an unbounded number of points | 800–1500 |
| Borel gates, phases | our `exists_stronglyMeasurable_implementers` | two-parameter shrinking gates, neighbour maps, initial diffeomorphisms g_Q | 1000–2000 |
| local lifts with a filled partition | `IsPasted.commute_place` | measurable a ↦ a_k, varying number of factors | 800–1500 |
| circuit and assembly | `BinCircuit` | windows of 14 bins, unbounded products | 1200–2000 |

Total 7600–14000 lines on top of L38 §4. These are guesses, not measurements.

## 3. A construction with finite sums

### 3.1 Three facts that make it work

**Fact A, gates from the transitions alone [P].** Let π be pasted for cuts (x_i, r_i, W_i), n ≥ 3 cuts. Let W′ be *any*
two-copy transition at centre x′, radius r′ with |x′ − x_i| + r′ ≤ r_i, and let the two neighbouring middles lie in the
shoulders of length 1/8 of both x_i and x′. Put g = placePair_{i−1,i}(W′W_i*). Then a ↦ gπ(a)g* is pasted for the data with
(x_i, r_i, W_i) replaced by (x′, r′, W′).
*Proof.* Conjugation keeps a locally normal family. By `arc-generation.off_finite` it is enough to check arcs I that avoid
the ends of the old and new middles. (i) For I in the old middle i, π(a) = pair(W_iaW_i*), which goes to pair(W′aW′*). This is
the new value: in the new middle by definition, to its left it is a⊗1, to its right 1⊗a. (ii) For I in core i−1, a lies in
the left shoulder of both, so W′W_i* commutes with a⊗1. Core i is the mirror image. (iii) The middle of cut i−1 acts by
elements of A(J)⊗̄A(J) in the slots i−2, i−1. As in (ii), g commutes with place_{i−1}(b) for b ∈ A(J), since J lies in both
left shoulders, and with slot i−2 because n ≥ 3. So it commutes with the whole image by `commute_placePair`. Cut i+1 is the
mirror image. (iv) All other cores and middles use other slots. ∎
This replaces the gate (4) of L38 §4, (U(f)⊗U(f))π_P(U(f))*: no diffeomorphism, no phase, and it also *moves* a cut.

With W_{x,ρ} = (R(x)⊗R(x))W_{0,ρ}R(−x) (`two-copy-family`, last clause) the gates G = W_{x′,ρ′}W_{x,ρ}* are strongly
continuous in (x′,x), of period one, covariant, (R(u)⊗R(u))G(x′,x)(R(u)⊗R(u))* = G(x′+u,x+u), and path independent,
W_{x″}W_{x′}*·W_{x′}W_x* = W_{x″}W_x*. Only one unitary W_{0,ρ_k} per stage is needed.

**Fact B, strong is norm [P, and proved in Lean in the scratch file: `norm_of_intertwines`].** If A is irreducible and
D : H → K satisfies π(a)D = Da for all local a, then D*D commutes with every A(I), so it is a scalar and ‖D‖ = ‖DΩ‖.
So a difference of two vacuum intertwiners of the *same* π is small in operator norm as soon as it is small on Ω.

**Fact C, a law without integrals [P].** Let |·| be the distance to ℤ, g_ε(u) = (max(0, 1−|u|/ε)/ε)^{1/2} and ε ≤ 1/2. If
h = 1/L and ε/h ∈ ℕ, then Σ_{s mod L} h·g_ε(hs+t)² = 1 for **every** real t (hat functions of width ε at spacing ε are a
partition of unity; add ε/h translates). Checked numerically to 4·10⁻¹⁵.

### 3.2 The data

- Reference: m cuts ξ_i, **m even**, gaps in [t_min, t_max], t_max < 1/16, with vacuum isometry J_*. Subtract ξ_0, so ξ_0 = 0.
- Stage k: n_k = 8·2^k bins, N_k = m·2^k labels, radius ρ_k = 2^{−k}ρ_0 for all cuts, ρ_0 ≤ min(1/128, t_min/16). A configuration is a function
  x : labels → ℝ/ℤ. Passing to k+1, label i becomes 2i and the new cut between i and i+1 is 2i+1. Label 0 stays 0.
- Law: F_0(x) = Π_{i≥1} g_{ε_0}(x_i − x_0 − ξ_i), F_{k+1}(x,y) = F_k(x)·Π_i g_{ε_{k+1}}(y_i − x_i − ½|x_{i+1} − x_i|).
  F_k is continuous on the whole torus and invariant under x ↦ x+u. By Fact C, summing the newest labels first,
  Σ_{x∈grid} h^{N_k}F_k(x)² = 1 for every h = 1/L with ε_jL ∈ ℕ for j ≤ k.
- Gaps: choose 2^kε_k ≤ 2^{−k−6}t_min. If F_k(x) ≠ 0 then every gap is within 2^{−k}t_min/8 of 2^{−k} times a reference gap,
  because a gap is halved up to ε_{k+1}, and the gaps add up to one turn. So gaps are below 1/n_k: **there is no bad event**.
- Vacuum: J_0(x) = R(x_0)^{⊗m}·Π_i pair_{i−1,i}(W_{x_i−x_0,ρ_0}W_{ξ_i}*)·J_*·R(−x_0), with ρ_0 + ε_0 ≤ the reference radii.
  J_{k+1}(x,y) = Ins(x,y)·fill_Ω·Sh_k(x,x)·J_k(x), where Sh_k(x′,x) = Π_i pair_{i−1,i}(W_{x′_i,ρ_{k+1}}W_{x_i,ρ_k}*), **first all even
  i, then all odd i**, fill_Ω puts Ω in the odd slots and Ins is the product of the L38 gates W_{y_i,ρ_{k+1}}T_{y_i} on slots 2i, 2i+1.
- J_k(x) is an isometry and strongly continuous on the whole torus. If F_k(x) ≠ 0 it intertwines the vacuum with π_x (Fact A,
  L38 §4). J_k(x+u)R(u) = R(u)^{⊗}J_k(x) for all real u, because every factor is covariant and the order depends on labels only.
- Grids: L_k with n_k | L_k, L_k | L_{k+1}, ε_jL_k ∈ ℕ for j ≤ k, and h_k = 1/L_k chosen small **after** F_k and J_k, which do not
  depend on it.

One-bin alphabet β_k = (labels → Option(grid points of the bin × I)), I ⊆ ℕ an index set of an orthonormal basis of H: for each
label, absent, or a place and a basis letter. It is countable because there are finitely many labels. 𝒟_k = ℓ²(ℤ/n_k → β_k).
For each x on the grid let ι_x : H^{⊗N_k} → 𝒟_k be the evident isometry; ranges for x ≠ x′ are orthogonal. The code is
        T_kξ = Σ_{x∈grid} h_k^{N_k/2} F_k(x) ι_x( ⊗_iR(−x_i) · J_k(x)ξ ).

### 3.3 The fields, one by one

- **Isometry [P].** Orthogonal ranges, J_k(x) isometric, normalisation above.
- **Exact shift law [P].** 1/n_k is a multiple of h_k and S_kι_x = ι_{x+1/n_k}. Substitute x → x+1/n_k in T_kR(1/n_k), with
  F_k(x+u) = F_k(x) and J_k(x+u)R(u) = R(u)^{⊗}J_k(x). The seam is harmless because R(1) = 1.
- **`BinCircuit` [P; the Lean form of the gates is B].** Parent isometry: a label at p goes to M^{−1/2}Σ_{c<M}|Mp+c⟩, M = L_{k+1}/L_k,
  with its basis letter unchanged; this stays in the bin and gives the `pair` matrix. Then gates that keep all old places:
  (1) *creation*: if labels i, i+1 are present, the unit vector "2i+1 absent" is exchanged with Σ_y h_{k+1}^{1/2}g(…)|y,Ω⟩ by
  the reflection 1 − |v−w⟩⟨v−w|; (2) *moves*: Sh_k(x′,⌊x′⌋) in moving coordinates, i even, then i odd; (3) *insertion*.
  ⌊x′⌋ is read off the place itself. Each gate needs labels i, i+1 (or i−1, i) only, which lie in one parent bin or two adjacent
  ones. Windows of 2 parent bins = 4 child bins, two residues mod 2: depth 2 + 2·2 + 2 = **8**, width **4**, for all k.
  Within one of these steps the gates act on disjoint pairs of slots, so they commute and can be sorted into windows. If a
  required label is missing, doubled or too far away in the window, the gate is the identity, so it is unitary on all of 𝒟.
- **Summable error [P].** V_kT_k and T_{k+1} have the blocks h^{N/2}Πg·Ins·fill_Ω applied to F_k(x)Sh_k(x′,x)J_k(x) and to
  F_k(x′)Sh_k(x′,x′)J_k(x′), where x = ⌊x′⌋, |x′ − x| < h_k. Hence ‖V_kT_k − T_{k+1}‖ ≤ sup_{|x′−x|≤h_k} ‖F_k(x)Sh_k(x′,x)J_k(x) −
  F_k(x′)Sh_k(x′,x′)J_k(x′)‖. If both F are nonzero, both terms are multiples of vacuum intertwiners of the *same* representation
  (cuts x′, radius ρ_{k+1}), so by Fact B the norm is the norm on Ω. If one F vanishes this is trivial, the other term being a
  multiple of an isometry. The value on Ω is a continuous function of (x′,x) on a compact torus and vanishes for x′ = x,
  so it is ≤ 2^{−k} for h_k small, **whatever L_{k+1} is**. Here h_k + ρ_{k+1} ≤ ρ_k is needed for Fact A.
- **Lifts [P; Lean form B].** For I ⋐ J and k large take a run of bins inside J that contains all cells near I with two
  neighbours on each side. For window content c with places x_c choose one x̂(c) with F_k(x̂) ≠ 0 whose part in the window is x_c,
  independent of a, and act by π_{x̂}(a) in moving coordinates; act by 0 if there is none, and for small k. π_x(a) commutes with all
  slots outside the window (`commute_place`), and π_x(a) = π_{x̂}(a) when x, x̂ agree in the window, by `off_finite`: on arcs in cores
  and middles the two formulas are literally the same. No filler is needed since N_k is fixed. So a_kT_k = T_ka **exactly** for
  large k, ‖a_k‖ ≤ ‖a‖ and (a_k)* = (a*)_k.

### 3.4 Answers to the questions about variants

- *What replaces E and the marked point?* F_0 replaces E; label 0 is the marked point and carries the anchor of J_0.
- *Why is J the same function under both laws?* J_k(x) is defined for all real x, before any grid. A law only weights it, and
  rounding is corrected by Sh_k(x′,⌊x′⌋). Moving label 0 has a holonomy (J_0 is not parallel for these gates), but it tends to
  0 on Ω with h_k, and Fact B turns this into a norm bound. Without the moves one gets only strong convergence in ξ.
- *Must old places be respread?* Yes [P]: for φ ∈ ℓ² of a discrete group, ⟨φ, φ(·−1/n_k)⟩ → 0, so an old cut kept on a countable
  set of places cannot stay nearly invariant.
- *Your Bernoulli law* also works as a law: with mean t = λh in a coarse cell, "at most one child" against independent children
  has 1 − overlap ≈ t²/4 per cell (numerics: 0.246 at t = 0.025), so squared distance ≈ λ²h/2 per colour. But it brings back
  unbounded counts, tails, a bad event and fillers. The fixed number of labels is better in every respect.
- *New cut at the exact midpoint* fails [B]: it stores the old places in cuts far away in label, and respreading them is not
  local. The jitter ε_k at each stage is what makes every step local.
- *Deterministic equally spaced cuts* [U]. u_kJ = S_kJR(−1/n_k) is a unitary on the space of vacuum intertwiners of π_{P_k}.
  Natural gates give V_ku_k = u_{k+1}²V_k, so from u_kJ_k = J_k one gets only u_{k+1}² = 1 on V_kJ_k. Its part with
  eigenvalue −1 is uncontrolled, and Lemma 0 does not apply since that defect is not small. With multiplicity one u_k is a
  phase. I have neither an example of failure nor a proof of success.
- *One marked cut in superposition* gives the exact law T = n^{−1/2}Σ_s|s⟩S^sJR(−s/n), but the step |s⟩ → |2s⟩, |2s+1⟩ must turn J
  into its half-step rotation. If the circuit is natural away from the mark, the two vectors would have to look the same far
  from the mark, and nothing gives that. The argument fails there; I have no proof that no circuit exists.

### 3.5 Repairs of the review (part of the construction)

- **R1, one window per gate.** The window that starts at parent bin p runs exactly the gates whose *left* label (2i, or 2i−2 for a move) has its place
  in p. Otherwise a pair inside one bin meets its gate twice, and creation undoes itself.
- **R2, creation.** The gate acts only if each of the labels i, i+1 occurs once in the window, their forward distance is between ¾·2^{−k}t_min and 1/n_k,
  and 2i+1 occurs at most once in the window. It is the identity otherwise. Only then is |w⟩ a unit vector inside the window.
- **R3, grid.** Also h_k ≤ 2^{−k}t_min/8, since the gates read the new places x′ while F_k controls ⌊x′⌋.
- **R4, order.** The product in J_0 is ordered like Sh_k: even i, then odd i. Neighbouring gates W′W* need not commute, unlike the gates (4) of L38.
- **R5, absorbing unitary.** T₀ needs no new hypothesis. It follows from the spatial split with b = 1 (`refinement-gates`), or from
  `HasSpatialArcRepresentations` applied to d ↦ W*(d⊗1)W.
- **R6, alphabet.** β_k uses the *offset* of a place in its bin, as `Fin g` in the draft; otherwise the shift is not a bin shift.
- **R7, lifts.** x̂(c) has exactly the labels and places of c in the window.
- **R8, lifts of places.** Take ξ_0 = 0 in the reference data from the start. When x_0 crosses 0, all real lifts jump together, never one alone.
- **R9, reference radii** (found while writing `definitions.md`). r_i ≤ 1/32 for the reference cuts. Gaps below 1/16 alone allow r_i close to 1/16, and then
  a neighbouring middle can leave the shoulder of length 1/8 after the first moves. `exists_code` in `Draft.lean` lacks this condition.

The error estimate also uses `pasted-representation.unique`: both terms intertwine the vacuum with families pasted for the same data.

**Compared with L39.** Lost: the explicit error 2√p_k (here ≤ 2^{−k}, by a choice of h_k that depends on the net), exact equality on good
configurations, and one-bin spaces that depend on H alone. L94 uses none of these. Upstream rows outside L94 that use the Poisson law are not served.
Lifts become exact for large k, with a threshold uniform in a. Every module must say in its notes that this is not the argument of L39, and
`review_waived` cannot be used.

## 4. Recommendation

**Take the route of §3.** Modules (Lean lines are guesses, an error of a factor two is possible):

| Module | Content | Lines |
|---|---|---|
| `cut-change` | Fact A (`changeCut` in the draft); replaces the radius gate of `refinement-gates` | 300–450 |
| `cut-insertion` | all N new cuts at once: H^{⊗N} → H^{⊗2N}, Ω in the odd slots, gates W_yT_y; in `refinement-gates` | 600–900 |
| `intertwiner-norm` | Fact B, done in scratch | 50 |
| `pasted-locality` | π_x(a) = π_{x̂}(a) if the cuts near I agree; π_{x+u} from π_x by rotation | 250–400 |
| `grid-cut-law` | Fact C, F_k, normalisation, invariance, gap bounds; no operators | 450–700 |
| `moving-vacuum` | J_k: isometric, strongly continuous, covariant, intertwines where F_k ≠ 0 | 600–900 |
| `word-fibres` | ι_x, lifting an operator from a run to 𝒟, controlled gates on two slots, their bin support | 800–1200 |
| `spread-isometry` | the parent isometry and its product matrix | 300–500 |
| `cut-circuit` | creation, moves, insertion as a `BinCircuit` of depth 8, width 4, and its action on ι_x | 800–1200 |
| `cut-code-lifts` | the lifts | 400–700 |
| `cyclic-vector-code-exists` | choice of ε_k, ρ_k, L_k; the error; assembly | 500–800 |

Total 5000–7800, of which about 1000 belong to L38 §4 in any route. **Definitions:** vacuum intertwiner of a family π, cut letters
(β_k), the law F_k, the vacuum family J_k; the rest can stay private. `poisson-tail` and `bad-event-bound` are then not used here.

**Asked of `refinement-gates`.** (1) Fact A in place of gate (4). (2) Insertion of all cuts at once, one per cell, with labels
i ↦ 2i, new 2i+1; one cut at a time forces the types H^{⊗(N+j)}. It needs a unital normal map place_i ↦ place_{2i}. (3) Gates given as
two-slot operators that depend only on their own cut(s), one constant radius per stage. (4) Covariance: T_x = R(x)T₀(R(−x)⊗R(−x)).
(5) Strong continuity in the cut, not Borel. Only x varies, so it follows from that of R.

**Asked of `reference-vacuum-copy`.** An even number of cuts, all gaps below 1/16, and the intertwining relation for all proper
arcs, not only those of the line. If m must be odd, a third class of moves (depth 10) repairs it. The radii and W_i are free.

**Risks.** (a) `word-fibres`: tensor powers against words is where the estimate is weakest; build it first. (b) The cyclic order
and the lifts of places to ℝ at label 0. (c) The hypotheses on the net are as untested for a non-trivial net as before. (d) All-at-once
insertion was checked in the review in outline only.

**Checked numerically.** Normalisation, shift invariance (of F_1²) and gap bounds of F_1 for m = 3; error of respreading F_0 falls from 0.45
to 0.035 for L = 24 to 384; covariance and path independence of the gates, isometry and exact shift law in a toy model with H = ℂ²
(errors below 10⁻¹⁴). The toy model has no net, so it does not test Fact A or the intertwining.
