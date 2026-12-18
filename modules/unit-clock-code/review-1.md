# Review 1 of unit-clock-code
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date 2026-12-18.
Verdict: ACCEPT

## Findings
1. **nit**, steps <2>5–<2>9: each row field quantifies over every move edge e with the given src and
   tgt, not only the edge named in the step. The proof's argument already covers this, because the
   weight depends only on whether the source word has a B⁰ (clock-move-edge-weight reads the letter of
   the source word at the anchor). State it once in <1>4: "the weight is δ iff the source word is an
   idle word".
2. **nit**, step <2>10: the step is correct, but it concerns the components of the second argument.
   K5 needs only that κ_w(kernelVec v)_w and (kernelVec v')_w are both nonzero at the final branch
   word alone, and the same distinctness argument gives that. Also say that the summands of
   `kernelVec` sit at pairwise distinct words, so that no component is the sum of two terms.
3. **nit**, <1>2: the last sentence ("the distinguished pair matches … ‖1‖ = 1") is about the inputs of
   selector-path, not about the `scalar` output. Keep it as a remark or drop it.

## Checked
- **Statement.** This is an existence example: one candidate, F_w = M_e = S, α = β = 1, F⁰ = M⁰ = G⁰ = ℂ,
  i⁰ = j⁰ = id, m = n − 1, Y_k = ⊤. It is true for every K and every unitary Sh. Small case n = 2:
  m = 1, Z = 1 + 3δ², and the kernel vector has components at the idle word, one sweep, the done word
  and one branch. The single branch k = 0 satisfies k + 2 = n, so it is the final head word.
- **scalar.** ‖id_S‖ ≤ 1 (also for S = 0). With f' = g' = (f+g)/2, 2(|f−f'|² + |g−g'|²) = |f−g|², which
  is equality. A matching pair f = g gives f = f·1.
- **Chart, field by field.** `length` is the second alternative. `antitone` holds since all Y_k = ⊤.
  `idle`/`sweep`/`done` are T(s) = 1⊗s, a unitary S ≃ ℂ⊗S. `branch` is T corestricted to the range of
  ⊤.subtype.lTensor ℂ, and that range is everything. `absent` and `row_absent` are vacuous because
  m = n − 1 ≥ 1. id.rTensor S = id. With α = β = 1 every row is x_tgt − λ_e x_src. I checked each row
  field against the orientation in the db lean_form and the weights from the Lean `MoveEdge.weight`
  (match on the source letter at the anchor). row_start: src idle, tgt sweep 0, weight δ, giving
  ‖T x_sweep − δ T x_idle‖. row_sweep: src sweep y, tgt sweep y+1, weight 1, giving
  ‖T x_{y+1} − T x_y‖. row_done: src done, tgt sweep with y + 2 = n, source pair LB¹, weight 1, giving
  ‖T x_sweep − T x_done‖, as required with j⁰⊗1 = id. row_branch: src idle, tgt branch 0, weight δ,
  giving ‖T x_b − δ T x_idle‖. row_extend: weight 1. All are equalities because T is a linear isometry.
- **K4.** A hop edge with src the idle word at j is anchored at j, its unique B⁰. replacePair puts R at
  j and B⁰ at finRotate j, which are distinct sites since n ≥ 2. So tgt is the idle word at
  finRotate j, including the wrap j = n − 1. The block operator of id sends the component
  T⁻¹(1⊗v) = v to v at tgt, which equals (c.idle (j+1)).symm (1•(1⊗v)).
- **K5.** In kernelVec the normaliser is (1 + (n + (n−1))δ²)^{−1/2} = Z^{−1/2} with Z = 1 + (2n−1)δ²
  (using n ≥ 1 for the cast of n − 1). κ is nonzero only on the words clockPathWord () j' (branch k)
  with k + 2 = n. Among the components of η_j that is only branch n−2 at j: the marks differ from P
  for idle, sweep and done, and (mark site, head offset) determine a branch word. There the component
  is δZ^{−1/2}·(branch)⁻¹(1⊗v) = δZ^{−1/2}v. Then
  ⟨δZ^{−1/2}v', (Z/δ²)K(δZ^{−1/2}v)⟩ = (δZ^{−1/2})(Z/δ²)(δZ^{−1/2})⟨v', Kv⟩ = ⟨v', Kv⟩. All the
  scalars are real and positive, so conjugation in the first slot does nothing.
- **K6.** Let r be the rotation (r w)_t = w_{t−1}, a bijection of W. U = (reindex along r) ∘ (Sh in
  every component), that is, piLpCongrLeft composed with piLpCongrRight. It is a LinearIsometryEquiv
  of PiLp 2: norms are preserved by reindexing the finite sum and by ‖Sh s‖ = ‖s‖, and the inverse is
  Sh⁻¹ with r⁻¹. r(idle_j) = idle_{j+1}, since B⁰ moves from j to j+1 mod n and R stays R. So
  U(single idle_j v) = single idle_{finRotate j} (Sh v) = single … ((c.idle (j+1)).symm (1•(1⊗Sh v))),
  with the factor 1 at the wrap as the statement has it.
