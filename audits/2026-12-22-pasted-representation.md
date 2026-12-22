ACCEPT WITH CHANGES

Reviewer: Claude Opus 5.6, 2026-12-22, independent of the design. Object: `scratch/nets/layer-b-step3/proposal.md` and
`Statements.lean`. Source: cft-anyons `a19ec78`, `research/net-junction.md` (L38) §§2–4, its review, and
`research/rational-time-zero.md` (L76) §3.

I found no false statement, no vacuous definition and no blocker or major finding. No type in `Statements.lean` has to
change. The changes concern one wrong example, rules that the proofs and the consumers need, and what §5 promises.

Lean evidence, in [Checks.lean](../scratch/review-pasted/Checks.lean) (the design file with my proofs after it; the only
`sorry`s are the 13 of the design). "Word for word" means the type of the design.

| Statement | Lean | Rests on |
|---|---|---|
| `generated_off_finite`, `eqOn_of_finite`, `eqOn_of_short` | word for word | nothing open |
| `exists_extension_of_short` | word for word | the two outputs of `circle-fragmentation`, as hypotheses |
| `commute`, `covariant`, `exists_line` | word for word | nothing open |
| `IsPasted.eqOn`, `commute_place_middle` | word for word | `exists_placePair` |
| `IsPasted.cut_chart` | without `hn`, otherwise word for word | `exists_placePair` |
| `exists_placePair`, `exists_isPasted`, `commute_place` | paper only | |

What is proved without open input has only the standard axioms. The proofs can be taken over.

## Findings

**Blocker: none. Major: none.**

**Minor**

- **M1. The example fails for n = 2** (proposal §2, last bullet: `x_i = i/n`, `r_i = 1/(4n)`). For n = 2 this gives
  `r_i = 1/8`, and `IsCircleCuts.small` asks `r_i < 1/8` (refuted in Lean, `example_fails`). Repair: `r_i = 1/(8n)`, n ≥ 2
  (`example_two` checks n = 2).
- **M2. The return from the line to the circle is missing in §5, and it needs inner continuity.** `single-cell-transport`
  and local rigidity give the vacuum intertwiner on bounded arcs only. `eqOn_of_finite` with F = {∞} does not extend it:
  an arc that misses ∞ may end there, and then it is not bounded. L76 §3 uses "normality, inner continuity and strong
  additivity at infinity". Repair: say so in the L76 item of §5 and list there the extra step "an intertwiner on the bounded
  arcs intertwines on every proper arc", with hypotheses strong additivity and inner continuity. "Not used: inner
  continuity" in §4 is right for the three modules only.
- **M3. "Choose ∞ off the enlarged cell" is a choice of the cell, and n = 2 may have none.** In Lean ∞ is the fixed turn 1/2.
  The transport needs it off the *closed* enlarged cell `[x_i − r_i, x_{i+1} + r_{i+1}]`. A point lies in at most two of
  these, so a cell exists for n ≥ 3. For n = 2 both contain both closed middles, so none exists if ∞ lies in a closed
  middle. Repair: the consumer assumes n ≥ 3 (L39 starts with 128 cuts) or takes "∞ off the closed enlarged cell" as a
  hypothesis.
- **M4. `placePair` needs a commutation rule, not only its value on `a ⊗ b`.** Add to the module, with M, N von Neumann
  algebras on H:
  if C commutes with `place i a` for a ∈ M and with `place j b` for b ∈ N, then C commutes with `placePair i j h T` for
  every `T ∈ vonNeumannTensor M N`. Add also `vonNeumannTensor ⊤ ⊤ = ⊤` (all operators). Uses: commutation in `exists`
  (core against middle, middle against middle), `commute_place` (M = N = all operators), and the insertion gate.
  Proof: for unitary C, `eqOn_of_eqOn_generating` for φ and CφC*; the commutant is spanned by its unitaries.
- **M5. `locally-normal-family` needs its closure rules** next to the definition: smaller sets of arcs, change of the
  values off A(I), conjugation by a unitary of K, composition with a normal unital star homomorphism B(K) → B(K'), and the
  constant family of a single map. Gate (4) and insertion use the third and fourth at once.
- **M6. §5 understates what L38 §4 needs for insertion.** The two representations live on powers with n and n + 1
  factors, so `eqOn_of_finite` cannot compare them directly. Missing is the normal unital star homomorphism
  B(H^{⊗n}) → B(H^{⊗(n+1)}) that inserts an identity slot at k, with `place j ↦ place (k.succAbove j)` and the same for
  `placePair`. It belongs to the module of the gates, not here. The text should name it.

**Nits**

- N1. `hn` is redundant in `cut_chart`: `hi : i - 1 ≠ i` excludes n = 1 (checked in Lean). It is redundant in `commute_place`
  too: for n = 1 the enlarged cell is the whole circle and no J exists. The table of §4 should say where n ≥ 2 is used
  (answer 3).
- N2. `exists`, compatibility: an arc in D_i and D_{i+1} needs no cutting. The intersection of the two charts meets no closed
  middle, and the arc is connected, so it lies in one core.
- N3. `commute`: the common arc is simply `I₂.compl`. It contains I₁ and J, which are open and miss I₂. The last step, from
  generators to A(I), is not in the sketch. It works for unitary b, and unitaries span A(J) (`CStarAlgebra.span_unitary`).
- N4. `covariant`: short arcs are not needed. Take F = the two ends of J and one point outside. An arc that misses F lies in
  J or is disjoint from J, and the induction step of `extension` applies.
- N5. State once: `nextCut x (i - 1)` is `x i` or `x i + 1`. Every use of a left neighbour needs it. Also a lemma that an arc
  which misses the ends of the middles lies in one core or one middle (`piece` in Checks.lean).
- N6. For gate (4), add the form of `covariant` with g⁻¹: `π_J(U g)* π_I(a) π_J(U g) = π_{g⁻¹I}(U(g)* a U(g))`.

## Answers

**1. Are the statements true as typed?** Yes, as far as I can tell. Ten of the thirteen are checked in Lean as listed.
- *Fin arithmetic.* `i - 1` for i = 0 is the last cut, and `nextCut` of the last cut is `x 0 + 1`. The core of the last cell
  wraps correctly. `r (i + 1)` after the last cut is `r 0`. For n = 2 the slots of the two middles are (1, 0) and (0, 1), as
  they should be. The gaps imply that all cuts lie within one turn and every core is shorter than one turn (`piece`).
- *Long and wrapping arcs.* A proper arc has a complement with interior, so the circle minus a point never occurs. A union of
  two meeting arcs with total length below 1 is a proper arc (`hull`).
- *δ.* For δ > 1 every arc is short, and the extension is π₀ itself up to values off A(I). δ ≤ 0 is excluded by `hδ`.
- *l.* For l ≤ 0 no arc satisfies `hI`. For 0 < l ≤ r_i only the middle is used. Lower bounds on l are not needed.
- *Closely spaced cuts.* The shoulders of length 1/8 may reach over several cells. This is harmless, since `exists` uses only
  the part within δ of the middle and `cut_chart` has `hleft`, `hright`.
- *Dimension zero.* H ≠ 0 by the unit vacuum. K = 0 is allowed and harmless.
- *Definitions.* None is vacuous for n ≥ 2. The trivial net satisfies `IsPasted` (with M1 repaired). For n = 1 the field
  `middle` is empty and `IsPasted` says nothing about the middle, so `eqOn` rightly assumes n ≥ 2. By `eqOn` and `cut_chart`,
  `IsPasted` is as strong as the chart description of the source.

**2. The sketches.**
- *`extension` (i).* Correct. The case distinction must be on the arc J_k, as in the proposal. If J_k meets s_kI, the hull is
  shorter than 2ε ≤ δ. The phase of D3 cancels. U(1) is a scalar by D3. (ii) and (iii) are correct. Checked in Lean.
- *Commutation of the short assignments.* Correct on paper, for n = 2 too: both values lie in the von Neumann algebras
  generated by the placements of A(M_i) and A(M_j) in the shared slots, and these commute by locality. It needs M4.
- *`commute` for complementary arcs, `covariant`.* Correct, checked in Lean, see N3 and N4.
- *Uniqueness from strong additivity alone.* Correct, checked in Lean. An arc that ends at a point of F is allowed as a
  generator, so no approximation from inside is needed. This is also why M2 is different.
- *`exists`.* Correct on paper with N2. *`commute_place`.* Correct on paper: J lies in the closed complement of the enlarged
  cell, hence in its interior; its pieces lie in cores j ≠ i and in middles whose two slots differ from i. It needs M4.

**3. The table of §4.** Right for the net hypotheses. Haag duality enters only through the field `middle` of
`IsTwoCopyTransition`, that is, in the construction of W. Inner continuity and D0 are not used. `covariant` needs no D3
(neither my proof nor the sketch uses it). n ≥ 2 is used in `exists` (as stated), `unique` and `commute_middle`. In `cut_chart`
it is contained in `hi`.

**4. The consumers.**
- *`single-cell-transport`*, with K = H^{⊗n}, ι = `place i`:

| Hypothesis | Source here |
|---|---|
| `hSA` | hypothesis on the net |
| `hlam` | `exists_line` for the family restricted to bounded arcs (M5) |
| `hcore` | field `core` |
| `hmid₁`, `hmid₂` | `commute_place_middle` for cut i with j = i, for cut i + 1 with j = (i + 1) − 1 |
| `hout` | `commute_place` |
| `hρ`, `u`, `huK` | not from here: the conjugate η localised in the core and its transporter to an arc off the enlarged cell, from `HasLocalRigidity` |

  To add: M2, M3 and the change from turns to the real chart.
- *Local rigidity.* The reduction to one unitary equivalence on A(I') is correct: a bounded J disjoint from I lies in
  `I.compl`, and π_J = π_{I.compl} on A(J). Use `HasLocalRigidity.exists_of_criterion`, which allows K = H^{⊗n}. The type III
  truth also needs H and H^{⊗n} separable and A(I') a type III factor. I found no separability instance for
  `HilbertTensorPow` in the library.
- *Gate (4).* `cut_chart` with l = 2r applies: L38 has r ≤ 1/128, and its doubled middles reach no other middle.
  `covariant` in the form N6, conjugation by U(f) ⊗ U(f) and `twoCopy_middle_agrees` (which uses inner continuity) give
  the chart with radius r'. `IsCircleCuts` allows different radii, so cuts can be shrunk one at a time. Missing: M5.
- *Insertion.* It uses `IsTwoCopyTransition.left` and `right` on whole old middles, not `cut_chart`. Missing: M4, M6.
- *Rotations (L39).* Shifted cuts need no renormalisation. Renaming the first cut permutes the slots and needs a rule for
  `placePair` under `permUnitary`. That is for L39.

**5. A gap in the source?** No gap in the independence of (3). One sentence is imprecise: "At each move use the common chart
when the support intersects the interval, and commutation otherwise." If the support misses the interval but touches its end,
no arc containing the closed support is disjoint from the interval, so commutation does not follow from disjointness. Read
"the short arc containing the support" for "the support". The review of L38 reads it that way, and so does the proposal.

**6. Is `locally-normal-family` the right notion?** Yes. One map on all arcs is wrong (ruling of 2026-12-21). Bundled star
homomorphisms on the subalgebras A(I) would put a dependent type into every inclusion. A pair of line representations for two
points at infinity would need its own compatibility. Total maps with laws on A(I) feed `normal-extension` directly: the
proofs above needed no coercion between algebras. I would keep it, with the rules of M5.

## Not checked

- `exists_placePair`, `exists_isPasted` and `commute_place` in Lean.
- `circle-fragmentation`: I used its two outputs as hypotheses, in the form of the landed interface.
- Any non-trivial net. L38 §4 beyond what the two gates take from this design: Borel and local dependence.
- The literature truths. I relied on `db/truths/nets.toml`.
