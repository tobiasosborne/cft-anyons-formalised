# `refinement-gates` (L38 §4): proposal

2026-12-22. Reviewed: accepted with changes (`audits/2026-12-22-refinement-gates.md`); this version has the changes. Source: L38 §4 and §2, its
review, and L39 §§2–4, all at a19ec78. "Lean" means proved. The proofs were in `Draft.lean`, which is now ported to the Lean files of the four modules and removed. "Paper"
means that I give the argument here and `SourceRoute.lean` has a `sorry`. That file is not in the repository; a copy is in `scratch/nets/gates-source/` of the main checkout. The entries are in `db/`. Interfaces: `modules/<id>/module.toml`.

**Result.** Both gates of §4 have one form. For unitaries V, V′ : H → H⊗H let g(V, V′) = V′V*. It takes the chart Ad V to the chart
Ad V′ on *all* operators, so only the commutation with the other charts needs a proof. No diffeomorphism, implementer, phase, type III
algebra, Haag duality, inner continuity or measurable choice enters §4. Change of a cut and insertion of a cut in every
cell at once are proved in the draft.

## 1. Answers to the questions of the task

**Change at one cut (Fact A).** Verified, `IsPasted.change`, Lean, no open input. Data: π pasted for (x, r, W); W′ any transition at
(x′, r′) whose middle lies in the old middle, |x′ − x_i| + r′ ≤ r_i; the two neighbouring middles lie in the shoulders of W_i and W′.
Then a ↦ gπ(a)g* with g = pair_{i−1,i}(W′W_i*) is pasted for the data with (x_i, r_i, W_i) replaced by (x′, r′, W′).
- *Old middle:* π = pair(Ad W_i) goes to pair(Ad W′). In the new middle this is the new value. In the two rings between the
  middles it is a⊗1 or 1⊗a, because the rings lie in the shoulders of W′. This uses r_i < 1/8 through the inequalities.
- *Neighbouring cores and middles:* a in the left shoulder of both transitions gives W′W_i*(a⊗1) = (a⊗1)W′W_i*. The mirror image holds on
  the right. The leg of the middle i−1 in slot i−1 is of this kind, and its other leg is in slot i−2.
- *n = 3:* the middles i−1 and i+1 share the slot i−2 = i+1. The gate does not act there, so nothing changes in the proof.
- *n = 2:* then i−2 = i and the gate meets both legs of the other middle, one of which lies on the wrong side. But the
  inequalities already exclude n = 2: both cells would be at most 1/8 long and fill the circle. So `hn` is not a hypothesis.
- Strong additivity is used once in each of the two cores next to the cut, to remove the old end. Nowhere else.

**The gate of the source.** Let W^f = (U(f)⊗U(f))WU(f)*. W^f is a transition at radius r′ as soon as f maps the left shoulder, the middle and the
right shoulder of W onto those of W^f. Closed support in (x − 1/8, x + 1/8) gives this for the shoulders. Inner continuity is not
needed. By `cut_chart` the gate (4) is pair(W^f W*), a special case of Fact A. To pass from W^f to the prescribed W_{x,r′} the source
needs `middle_agrees` (inner continuity) and `unique`. With g(W_{x,r}, W_{x′,r′}) there is nothing to pass: the target is prescribed.
Gates at one cut compose, g(V′,V″)g(V,V′) = g(V,V″), and g(V,V) = 1, both Lean. The target representation depends on the final cuts only.

**Absorption.** Your reading holds, `exists_absorb`, Lean: `HasSpatialSplit` with c = 1 gives S with SdS* = d⊗1 for d ∈ A(I₁), and T = S*. The
insertion gate is W_yS_y* = g(S_y, W_y). Type III does not enter §4. The spatial split stays a hypothesis on the net.

**All cuts.** `change_all`, Lean: the final data x′, r′, W′ replace all old ones, and the product is (odd round)·(even round), so the even labels act
first. With an even number of cuts the gates of one round act on disjoint pairs of slots (`commute_round`); for an odd number a third round
is needed. The hypotheses force n ≥ 9 (in the statement). Two warnings. **Neighbouring gates W′W* need not commute.** The finite route fixes the
order by labels and does not need it; the rounds by bins of the source need it for covariance (§5). **Passes over all cuts do not compose**, only gates
at one cut do: an odd gate of the first pass stands before an even gate of the second. The last representation depends on the last cuts
only, an intertwiner carried along depends on the history.

**One cut or all cuts at once.** All at once, `insert_all`, Lean: H^{⊗n} → H^{⊗2n}, i ↦ 2i, fresh 2i+1. The seam has no special case, since
(2i)+1 = 2i+1 and (2i+1)+1 = 2(i+1) also in the last cell, whose new cut lies in (x_{n−1}, x_0 + 1). The gates act on the disjoint pairs (2i, 2i+1). The
hypotheses force n ≥ 5 (in the statement). Insertion of one cut would serve only the route of the source; it is in this folder at 1101601.

**Covariance.** Lean. If W and S satisfy W_{x+u}R(u) = (R(u)⊗R(u))W_x, then g_{x+u}(R(u)⊗R(u)) = (R(u)⊗R(u))g_x, exactly. `two-copy-family` has
this clause. S_x = (R(x)⊗R(x))S_0R(−x) has it (`exists_absorb_family`) and absorbs A((x−1/8, x+1/8)). This is Repair 1 of the review.
Both families have period one, since R(1) = 1. On H^{⊗n}: G(x+u, x′+u)R(u)^{⊗n} = R(u)^{⊗n}G(x, x′) for the pass over all cuts, and
G(y+u)F R(u)^{⊗n} = R(u)^{⊗2n}G(y)F for insertion after filling with Ω.

**Continuity.** Lean. A covariant family and its inverses are strongly continuous in x, and (x, x′) ↦ g(S_x, S′_{x′}) is jointly strongly
continuous, from the continuity of R alone. Placed gates and their products over all cuts are strongly continuous too, Lean. Per stage one needs one
unitary W_{0,ρ} and once S_0. For a finite or discrete set of cuts nothing at all is needed. Borel dependence matters only if
the radius varies with the neighbours. `two-copy-family` has measurability in (x, r), and the inverses would need a short argument.
I leave it out.

**Localisation.** Lean: a gate in the slots p, q commutes with every operator in another slot and with every gate on a disjoint pair.
It depends on (x_i, ρ, x′_i, ρ′) only, respectively on (y_i, ρ′). In moving coordinates it depends on differences of cuts only, and then also on x_{i−1}, because slot i−1 is turned by R(−x_{i−1}).

**Inequalities.** All are hypotheses of the statements, in turns; g_i is the gap of cell i.

| Statement | Needs | Enough |
|---|---|---|
| `change` at i, `change_all` | nesting; g_{i−1} + r_{i−1} and g_i + r_{i+1} at most 1/8, also with x′ for x_i | gaps + shift + radius ≤ 1/8 |
| `insert_all` in i | x_i + r_i < y_i − ρ_i, y_i + ρ_i < x_i^+ − r_{i+1}; both ends of the enlarged cell within 1/8 of y_i | gaps + radius ≤ 1/8 |

Gaps below 1/16 with r = min/16 satisfy all of this with room: 17/256 < 1/8. The value 1/16 has no meaning of its own. With one constant
radius ρ_k per stage one needs |x′_i − x_i| + ρ_{k+1} ≤ ρ_k and half gaps above 2ρ_{k+1}, up to the jitter of the new cuts.

## 2. Definitions

I searched `db/definitions` for gate, slot, tensor, cut and refine. Reused: `circle-cuts`, `next-cut`, `pasted-representation`, `tensor-place`,
`tensor-pair-place`, `tensor-permutation`, `tensor-pad`, `circle-net-two-copy-transition`, `circle-net-spatial-split`. `bin-gate`, `word-gate`
and `spin-gate` are other notions. New:

| id | Lean |
|---|---|
| `transition-gate` | `transitionGate V V'`, the unitary V′V* on H⊗H |
| `operator-tensor-power` | `HilbertTensorPow.map n a`, the operator a^{⊗n} |
| `tensor-slot-extension` | `extendSlots f`; uniqueness is the rule `eq_extendSlots` |
| `tensor-slot-filling` | `fillSlots f ω hω`; `pad` is the case of one free slot, `fillSlots_succAbove` |

There was no tensor power of an operator: `operator-tensor` is for two factors, and `tensor-power`, `dual-power` and `vacancy-power` belong to
monoidal categories. `even-label`, `odd-label`, `interleave` and `vacuum-intertwiner` are entries of step 4; the draft has local copies.

## 3. Modules, each for one sitting

| Module | Rows | Review | Main outputs |
|---|---|---|---|
| `tensor-slot-extension` | none, helper | as usual | uniqueness, pair placements, filling intertwines, `pad`, a^{⊗n} against filling and pairs |
| `transition-gate-rules` | none, helper | as usual | gates at one cut compose, `absorb_family`, products of gates: unitary, covariant, continuous |
| `cut-change` | L38 | not waived | `change`, `change_all`, `round`, `family` |
| `refinement-gates` | L38 | not waived | `insert_all`, `family`, `intertwiner` |

Not waived, because W′W* replaces gate (4) and the spatial split replaces type III, which are new arguments. From outside only
`arc-generation.off_finite` is used. All proofs are in the draft.

## 4. Hypotheses on the net

| Output | strongly additive | spatial split | rotations | implementers, Haag duality, inner continuity, type III |
|---|---|---|---|---|
| `change`, `change_all` | yes | – | – | – |
| `insert_all` | – | only to get S | – | – |
| covariance, continuity | – | for S_x | yes | – |
| neighbouring gates commute (§5) | yes | – | – | Haag duality; implementers for the family |

A pasted representation and the transitions are data here. Their existence keeps the hypotheses of `pasted-representation.exists` and
`two-copy-base`. *Consistency:* the library proves for the trivial net strong additivity, the spatial split, rotations, implementers and that every
unitary is a transition. One Lean example has all hypotheses of `change_all` and `insert_all`: 16 cuts of the trivial net are moved with halved radii, then
one cut is inserted in every new cell. **No non-trivial net is checked.**

## 5. In `SourceRoute.lean`, not proposed

Only the route of the source would need these.
- `commute_gates_of_haag` (Lean): gates in the slots (p, q) and (q, s) commute if there is an arc L such that the first commutes with 1⊗A(L) and
  the second with A(L′)⊗1. This is Haag duality at L.
- `transitionGate_far`, `transitionGate_local` (paper): at a *fixed centre* (this says nothing about moved cuts) members of the family differ by implementers supported in (x−1/8, x+1/8), so their gate lies in
  A(J)⊗̄A(J) for this arc J. Together with the shoulders and strong additivity its legs lie in (x−m, x+1/8) and (x−1/8, x+m), where m is the larger radius. With
  L = (x_i+m, x_i+7/8) neighbouring gates commute.
- `renumber` (paper): cut 1 becomes cut 0 by a cyclic permutation of the slots. It is not needed while label 0 stays the marked cut.

## 6. Differences from the source, and what step 4 gets

- Gate (4) is replaced by W′W*, and the absorbing isometries by the spatial split. I found **no false step and no gap** in L38 §4. Its gates
  are correct but use more hypotheses. One warning: its sentence that gates at distinct cuts commute is about (4), and may not be
  carried over to W′W* without §5.
- Step 4 gets: an exact target representation that depends on the last cuts only, gates on two slots, exact covariance, strong continuity,
  and that vacuum intertwiners go to vacuum intertwiners under gates and under filling with Ω (`intertwiner_conj`, `intertwiner_fillSlots`, Lean).
- Step 4 does not get from here: the bin circuit, the dependence of π_I on nearby cuts only, the reference vacuum copy.

## 7. Open doubts

- The statement form "conjugated family is pasted" avoids `exists` and `unique`. A consumer with a given π′ applies `unique`.
