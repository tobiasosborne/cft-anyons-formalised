# `refinement-gates` (L38 §4): proposal

2026-12-22. Design with a Lean draft (`Draft.lean`, on the branch `t3/refinement-gates-design`). Reviewed: `audits/2026-12-22-refinement-gates.md`, ACCEPT WITH CHANGES; changes M1–M7 are being applied on the branch, this text is the reviewed version. Source: L38 §4 and §2, its review, and
L39 §§2–4, all at a19ec78. "Lean" means proved in the draft with the standard axioms only. "Lean*" means proved from the one open
statement `exists_extendSlots` (§3). "Paper" means that I give the argument here and the draft has a `sorry`.

**Result.** Both gates of §4 have one form. For unitaries V, V′ : H → H⊗H let g(V, V′) = V′V*. It takes the chart Ad V to the chart
Ad V′ on *all* operators, so only the commutation with the other charts needs a proof. No diffeomorphism, implementer, phase, type III
algebra, Haag duality, inner continuity or measurable choice enters §4. Change of a cut and insertion of a cut in every
cell at once are proved in the draft, the second one from `exists_extendSlots`.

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
Gates compose, g(V′,V″)g(V,V′) = g(V,V″), and g(V,V) = 1, both Lean. So the target representation depends on the final cuts only.

**Absorption.** Your reading holds, `exists_absorb`, Lean: `HasSpatialSplit` with b = 1 gives S with SdS* = d⊗1 for d ∈ A(I₁), and T = S*. The
insertion gate is W_yS_y* = g(S_y, W_y). Type III does not enter §4. The spatial split stays a hypothesis on the net.

**All cuts.** `changeList`, Lean: change the cuts of a list one after the other. With an even number of cuts take all even labels and
then all odd labels. In each round the gates act on disjoint pairs of slots. **Neighbouring gates W′W* need not commute** for arbitrary
transitions. The finite route fixes the order by labels and does not need it. The route of the source, with rounds by
bins, needs it for covariance. For the family of `two-copy-family` it holds, from Haag duality and strong additivity: §5.

**One cut or all cuts at once.** Recommendation: all at once, `IsPasted.insertAll`, H^{⊗n} → H^{⊗2n}, i ↦ 2i, fresh 2i+1.

| | one cut, `insert` | all cells, `insertAll` |
|---|---|---|
| status | Lean* | Lean* |
| labels | `succAbove`, cases before, at and after the cell, cut 0 after the last cell | (2i)+1 = 2i+1, (2i+1)+1 = 2(i+1) also at the seam: no cases |
| iteration | types H^{⊗(n+j)}, order inside a cell | none, one product of gates on the disjoint pairs (2i, 2i+1) |
| from `HilbertTensorPow` | `extendSlots` for `succAbove k`, `pad` | `extendSlots` for i ↦ 2i and its filling isometry |
| extra | none | `prod_mul_of_factor`, 25 lines |
| use | several cuts in one cell (route of the source) | one cut per cell and stage |

In both forms a new cut in the last cell gets a position in (x_{n−1}, x_0 + 1), so cut 0 stays cut 0.

**Covariance.** Lean. If W and S satisfy W_{x+u}R(u) = (R(u)⊗R(u))W_x, then g_{x+u}(R(u)⊗R(u)) = (R(u)⊗R(u))g_x, exactly. `two-copy-family` has
this clause. S_x = (R(x)⊗R(x))S_0R(−x) has it (`exists_absorb_family`) and absorbs A((x−1/8, x+1/8)). This is Repair 1 of the review.
Both families have period one, since R(1) = 1.

**Continuity.** Lean. A covariant family and its inverses are strongly continuous in x, and (x, x′) ↦ g(S_x, S′_{x′}) is jointly strongly
continuous, from the continuity of R alone. A placed gate inherits this from the normality of `placePair`. Per stage one needs one
unitary W_{0,ρ} and once S_0. For a finite or discrete set of cuts nothing at all is needed. Borel dependence matters only if
the radius varies with the neighbours. `two-copy-family` has measurability in (x, r), and the inverses would need a short argument.
I leave it out.

**Localisation.** Lean: a gate in the slots p, q commutes with every operator in another slot and with every gate on a disjoint pair.
It depends on (x_i, ρ, x′_i, ρ′) only, respectively on (y_i, ρ′). In moving coordinates it depends on differences of cuts only.

**Inequalities.** All are hypotheses of the statements, in turns; g_i is the gap of cell i.

| Statement | Needs | Enough |
|---|---|---|
| `change` at i | nesting; g_{i−1} + r_{i−1} and g_i + r_{i+1} at most 1/8, also with x′ for x_i | gaps + shift + radius ≤ 1/8 |
| `insertAll` in i | x_i + r_i < y_i − ρ_i, y_i + ρ_i < x_i^+ − r_{i+1}; both ends of the enlarged cell within 1/8 of y_i | gaps + radius ≤ 1/8 |

Gaps below 1/16 with r = min/16 satisfy all of this with room: 17/256 < 1/8. The value 1/16 has no meaning of its own. With one constant
radius ρ_k per stage one needs |x′_i − x_i| + ρ_{k+1} ≤ ρ_k and half gaps above 2ρ_{k+1}, up to the jitter of the new cuts.

## 2. Definitions

I searched `db/definitions` for gate, slot, tensor, cut and refine. Reused: `circle-cuts`, `next-cut`, `pasted-representation`, `tensor-place`,
`tensor-pair-place`, `tensor-permutation`, `tensor-pad`, `circle-net-two-copy-transition`, `circle-net-spatial-split`. `bin-gate`, `word-gate`
and `spin-gate` are other notions. New:

| id | Text | Lean |
|---|---|---|
| `transition-gate` | For unitaries V, V′ : H → H⊗H the gate from V to V′ is the unitary V′V* on H⊗H. | `transitionGate V V' : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)` |
| `slot-embedding` | For an injection f of {0..m−1} into {0..n−1}, the unital normal star homomorphism B(H^{⊗m}) → B(H^{⊗n}) with place_j(a) ↦ place_{f(j)}(a). | `extendSlots f` |
| `slot-filling` | For a unit vector ω, the isometry H^{⊗m} → H^{⊗n} that puts v_j in slot f(j) and ω in the other slots. | to be named `fillSlots f ω hω`; the draft has it inside `exists_extendSlots` |
| `doubled-labels` | i ↦ 2i and i ↦ 2i+1; the interleaving of two lists u, v of length n has u_i at 2i and v_i at 2i+1. | `evS`, `odS`, `interleave u v` |

`pad` and insertion at k are the case f = `succAbove k`. `placeGate` and `insertGates` of the draft can be written out in the statements.
`IsFineCuts` of the draft is not needed.

## 3. Modules, each for one sitting

| Module | Outputs (names in the draft) | Inputs | State, lines |
|---|---|---|---|
| `slot-embedding` | `exists_extendSlots`, `extendSlots_placePair`, `permUnitary_placePair`, the commutation rules | `tensor-*` definitions | the first is open; 250 |
| `transition-gate-rules` | `transitionGate_mul`, `_self`, `_mul_conj`, `_covariant`; `exists_absorb_family`; `continuous_covariant`, `continuous_transitionGate` | spatial split, rotations | Lean; 250 |
| `cut-change` | `IsPasted.change`, `IsPasted.changeList` | `arc-generation.off_finite`, `pasted-representation` (definition), `slot-embedding` for the commutation rules | Lean; 400 |
| `refinement-gates` | `IsPasted.insertAll`, `IsCircleCuts.interleave`, `intertwiner_conj`, the filling of an intertwiner | `slot-embedding`, `transition-gate-rules` | Lean*; 350 |

*Proof of `exists_extendSlots`, paper.* For the step n → n+1 use H^{⊗(n+1)} = H^{⊗n} ⊗ H, as `HilbertTensorPow` is built, and T ↦ T⊗1. This
is a normal star homomorphism, as for the private `amplify` in `TensorPairPlace.lean`. Iterate to the first m of n slots, then conjugate with a
permutation that extends f (`permUnitary_place`). The intertwining with the filling holds on product vectors for T⊗1. It
belongs next to `HilbertTensorPow`, whose construction is not exposed. It is the only open point of the recommended modules.

## 4. Hypotheses on the net

| Output | strongly additive | spatial split | rotations | implementers, Haag duality, inner continuity, type III |
|---|---|---|---|---|
| `change`, `changeList` | yes | – | – | – |
| `insertAll`, `insert` | – | only to get S | – | – |
| covariance, continuity | – | for S_x | yes | – |
| neighbouring gates commute (§5) | yes | – | – | Haag duality; implementers for the family |

A pasted representation and the transitions are data here. Their existence keeps the hypotheses of `pasted-representation.exists` and
`two-copy-base`. *Consistency:* the library proves for the trivial net strong additivity, the spatial split, rotations, implementers and that every
unitary is a transition. I checked the inequalities in exact arithmetic for n = 9, 16, 17 equidistant cuts, shifts, halved
radii and midpoints. There is no single Lean example that combines them. **No non-trivial net is checked.**

## 5. In the draft, not proposed for this tranche

Only the route of the source would need these.
- `insert`, one cut (Lean*).
- `commute_gates_of_haag` (Lean): gates in the slots (p, q) and (q, s) commute if there is an arc L such that the first commutes with 1⊗A(L) and
  the second with A(L′)⊗1. This is Haag duality at L.
- `transitionGate_far`, `transitionGate_local` (paper): members of the family differ by implementers supported in (x−1/8, x+1/8), so their gate lies in
  A(J)⊗̄A(J) for this arc J. Together with the shoulders and strong additivity its legs lie in (x−m, x+1/8) and (x−1/8, x+m), where m is the larger radius. With
  L = (x_i+m, x_i+7/8) neighbouring gates commute.
- `renumber` (paper): cut 1 becomes cut 0 by a cyclic permutation of the slots. It is not needed while label 0 stays the marked cut.

## 6. Differences from the source, and what step 4 gets

- Gate (4) is replaced by W′W*, and the absorbing isometries by the spatial split. I found **no false step and no gap** in L38 §4. Its gates
  are correct but use more hypotheses. One warning: its sentence that gates at distinct cuts commute is about (4), and may not be
  carried over to W′W* without §5.
- Step 4 gets: an exact target that depends on the last cuts only, gates on two slots, exact covariance, strong continuity,
  and that vacuum intertwiners go to vacuum intertwiners under gates and under filling with Ω (`intertwiner_conj` Lean, `intertwiner_pad` Lean*).
- Step 4 does not get from here: the bin circuit, the dependence of π_I on nearby cuts only, the reference vacuum copy.

## 7. Open doubts

- `changeList` treats an arbitrary order. That the even and the odd round are products over disjoint pairs is `commute_placePair_placePair`,
  but the number of cuts must be even. For an odd number a third round is needed.
- The statement form "conjugated family is pasted" avoids `exists` and `unique`. A consumer with a given π′ applies `unique`.
- The draft imports the helper file `PastedRepresentation/Cuts.lean`. Its public lemmas would become inputs, or `cut-change` lists
  `pasted-representation` as a module input.
