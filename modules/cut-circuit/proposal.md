# `cut-circuit`: design of the refinement circuit

Orchestrator of the tranche circuit, 2026-12-22. Not reviewed. The statements elaborate (`Draft.lean`) and pass a numerical test (`test_circuit.py`), limits below; only module 1 has a Lean proof, in the draft. Not the argument of L39: this is the circuit of
`modules/cyclic-vector-code-exists/proposal.md` §3.3 with the repairs R1–R4, written with the operators of `word-fibres` and `label-creation`.

**Point of the design.** No net, no transition and no law of cuts enters the circuit. It exists for **arbitrary** two-slot unitaries and creation amplitudes. The
concrete gates are put in at the end (module 4), and even there only maps from the circle to unitaries appear.

## Setting

Old ring: n bins, g offsets, labels `Fin N`. New ring: m = 2n bins, g' offsets, labels `Fin (2N)`; old label i ↦ 2i, new label 2i+1. 2g' = Mg.
Place = (bin, offset). `n` even, so 4 ∣ m; `N` even and positive, so N ≥ 2 and i−1 ≠ i.

- **Child place** (`child-place`, tranche words): number P = M(jg + o) + c, c < M, on the fine grid; bin ⌊P/g'⌋, offset P mod g'. It lies in the bin 2j or 2j+1, its point is that of (j,o) plus c/(m g') turns, and (p,c) ↦ child is bijective (`spread-isometry`).
- **`pair-window`** (new definition, ours). For bins j, j' of a ring of m bins: j' ∈ {a, a+1, a+2, a+3}, a = 2⌊j/2⌋. So j lies in the first parent of the run that starts at a.
  In Lean `InPairWindow (j j' : ZMod m) : Prop := j' ∈ cyclicArc m 4 ((2 * (j.val / 2) : ℕ) : ZMod m)`.
- **Windows.** The runs of 4 bins starting at a ≡ 0 mod 4 are pairwise disjoint, those with a ≡ 2 mod 4 also (4 ∣ m). Two layers.
- **R1.** The run starting at a runs the gate of a pair (left label s, right label t) exactly if s lies in the bins a, a+1. Each pair has one such run.

## Module 1, `pair-gate-layers`

Ring of m bins, 4 ∣ m, labels `Fin N`, bases b of H and B of 𝒟. κ any type, s, t : κ → `Fin N` with s i ≠ t i, a list l of elements of κ whose pairs {s i, t i} are pairwise disjoint, and
**any** unitaries U i q q' on H ⊗̂ H, i ∈ κ, q, q' places. Then there are two lists of gates ℓ₀, ℓ₁ (`BinGate B 4`), each with pairwise disjoint runs, such that for **every** x and ζ

    (∏ ℓ₁)(∏ ℓ₀) ι_x ζ = ι_x (∏_{i ∈ l} G_i) ζ,   G_i = placePair (s i) (t i) (U i (x (s i)) (x (t i))) if InPairWindow (x (s i)).1 (x (t i)).1, and 1 otherwise.

*Gate of the run A at a:* `windowOp` with z = 1 and T_c = ∏_{i ∈ l} (the pair gate with U i q q' if c shows s i exactly once, at q in the bins a, a+1, and t i exactly once, at q'; else 1).
T_c is unitary and slot local for c. On ι_x the run acts as the product of the G_i with s i in the first parent. Over all runs each i occurs once. The G_i commute since the pairs are disjoint.

## Module 2, `creation-layers`

Ring of m bins, 4 ∣ m, N ≥ 1, `near` **any** relation on places, α q q' y ∈ ℂ **any** amplitudes such that `near q q'` implies: q' is in the pair window of q, Σ_y |α q q' y|² = 1 over **all** places y,
and α q q' y ≠ 0 only for y in the pair window of q. Then there are ℓ₀, ℓ₁ as above such that for all q : `Fin N` → places with `near (q i) (q (i+1))` for all i (cyclically) and all letters e

    (∏ ℓ₁)(∏ ℓ₀) B(word with 2i at q_i, letter e_i, and 2i+1 absent) = Σ_y ∏_i α(q_i, q_{i+1}; y_i) · B(word with 2i at q_i, letter e_i, and 2i+1 at y_i, letter j₀).

*Gate of the run at a:* ∏_i `createOp` with t = 2i+1, s = 2i, s' = 2(i+1), condition "q in the bins a, a+1, and near q q'", amplitudes α restricted to the run.
R2 is the relation `near`. `creation-condition` of the database is one choice of it; the circuit does not need that entry.

## Module 3, `cut-circuit`

For arbitrary `near`, α as in 2 and arbitrary unitaries G i q q', K i q y on H ⊗̂ H there is C : `BinCircuit n m _ B B' 8 4` such that for every x : `Fin N` → old places with
`near (child x_i c_i) (child x_{i+1} c_{i+1})` for all i and all c, and every ζ, with x'_i = child x_i c_i,

    C.op (ι_x ζ) = Σ_{c : Fin N → Fin M} Σ_{y : Fin N → places} M^{-N/2} ∏_i α(x'_i, x'_{i+1}; y_i) · ι'_{interleave x' y} ( Ins · Fill · Mov · ζ ),

    Mov  = ∏_{i odd} placePair (i−1) i (G i x'_{i−1} x'_i) · ∏_{i even} placePair (i−1) i (G i x'_{i−1} x'_i)     (even i act first, R4),
    Fill = fillSlots evenLabel (b j₀),   Ins = ∏_i placePair (2i) (2i+1) (K i x'_i y_i).

Layers: creation 2, even moves 2, odd moves 2, insertion 2, so depth 8 and width 4. The moves act on the slots 2(i−1), 2i after creation; `extendSlots_placePair` and `extendSlots_fillSlots` bring them in front of Fill.
In the move at cut i the left label i−1 is at x'_{i−1}, and near (x'_{i−1}) (x'_i) gives the window. For the insertion the window of (x'_i, y_i) is the support condition on α; where α = 0 the term is 0.
Input from words: `spread-isometry`, the parent isometry with its product matrix and its action on `placedWord`.

## Module 4, `cut-refinement`

Now the cuts. ξ, q as in `grid-cut-law.gaps`, k, N = `cutCount m₀ k` with m₀ even, n even with n ≤ 8·2^k, 64q4^k ∣ n g, 64q4^{k+1} ∣ m g'. W, W', S : circle → (H ≃ₗᵢ H ⊗̂ H) **arbitrary**,
r : circle → unitaries of H with r_u Ω = Ω, Ω = b j₀; r need not be a homomorphism. Then there is C : `BinCircuit … 8 4` such that for all x with F_k(x) ≠ 0 and all ζ, writing x', z = interleave x' y also for the points on the circle,

    C.op ι_x (⊗ r(−x_i)) ζ = Σ_c Σ_y M^{-N/2} (m g')^{-N/2} ∏_i g_{ε_{k+1}}(y_i − x'_i − ½‖x'_{i+1} − x'_i‖)
                               · ι'_z (⊗ r(−z_l)) insertGates(S_y → W'_y) · fill_Ω · moveGates(W_x → W'_{x'}) ζ.

This is what the error estimate uses: with ζ = J_k(x)ξ and F_k(x)(n g)^{-N/2} in front, the difference to T_{k+1} has the blocks F_k(x')Sh(x',x')J_k(x') − F_k(x)Sh(x',x)J_k(x).
*Choice:* near q q' iff the point of q' is that of q plus t for a real t with 3/(4q2^k) ≤ t ≤ 1/n; α = (m g')^{-1/2} g_{ε_{k+1}}(…).
- F_k(x) ≠ 0 gives near for all children: by `gaps` 2^k·gap ∈ [1/q − 3/(64q), 1/16 + 3/(64q)], and children move by less than h = 1/(ng) ≤ 1/(64q4^k). Lower bound (15/16)·2^{-k}/q, upper bound 2^{-k}(1/16 + 1/(16q)) ≤ 2^{-k}/8 ≤ 1/n.
- near ⇒ window: at most 1/n, one parent bin, further. Σα² = 1: `sum_hat`. Support: ε_{k+1} = 1/(256q4^k) is less than half of the distance, so y lies between.
- Frames. Even i: G = (r(−x'_{i−1}) ⊗ r(−x'_i)) W'W* (r(x_{i−1}) ⊗ r(x_i)), x = ⌊x'⌋ read off the place itself. Odd i and insertion: the same with x' (and y) on both sides. N even: each pass covers every slot once.
  In front of Fill the frame on the odd slots is free since r_uΩ = Ω.

## Two rules for the proofs (from the review of `word-fibres`)

- Window operators of overlapping runs need not commute on the whole code space, since words that show a label twice are basis vectors too. Reorder gates only on the range of ι_x, by `word-fibres.action`,
  that is, as operators on the slots. Modules 1 and 3 state the action on ι_x only, and within a layer the runs are disjoint.
- `label-creation.action` needs the new label absent in **all** bins, not only in the run. In module 2 each label 2i+1 is absent everywhere until its own gate; for the runs after it `no-action` applies, with the label present.

## Test on a small case

`test_circuit.py` builds every gate literally as defined and compares with the formulas: modules 1–3 for N = 2, 4, n = 2, 4, 6, M = 1–4 and H = ℂ², creation also for N = 1–4, errors at most 2e-15. Without R1, or with the odd moves first, the error is of order 1.
Limits: module 4 only for N = 4, n = 2 and gaps 1/4, which violate the hypothesis on the gaps, so the arithmetic of the gaps is untested. Words that show a label twice are tested for unitarity only for one pair. H of infinite dimension is not tested.
