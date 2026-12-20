# Review 1 of refinement-complex
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-20.
Verdict: ACCEPT

Source: `research/reconstruction/refinement-complex.md` §6 at fcf0e13 (Inputs, degree table, d₀, d₁, d₂, PR108.6 (8), ⟨1⟩1–2),
and its review `research/reviews/reconstruction/refinement-complex.md` at fcf0e13 (PR108.6–7 §6 Inputs, PR108.6 ⟨1⟩1–2).

## Findings

1. **minor**, database entry `refinement-tower` (the sentence "In PR108 §6: K_l = K_{N_l}, …"). The source setting is an
   instance of the tower only on the domain that the upstream review added: every ring must admit the density and divergence
   insertions, i.e. N₀ ≥ 2k (review, "PR108.6–7 §6 Inputs"). Only there do the axioms Ḋ_k(h) = D_k and Ḋ_k(∂b) = 0 hold, and only
   there is the unit bottom simple, so that Ḋ_n is the derivative. The definition itself is unaffected. Repair: append "for even
   sizes 2k ≤ N₀ < ⋯ < N_L, as the upstream review requires" to that sentence. This touches the database, so it is the
   orchestrator's.
2. **nit**, step ⟨1⟩3: "Only idempotency and the orthogonality P′_σP′_τ = 0 at the target level are used." Idempotency is used at
   both levels (P_σ² = P_σ at the source level in ⟨1⟩2). Say "idempotency at both levels and orthogonality at the target level".
3. **nit**, interface note of `member`: "needs the orthogonality of the puncture projections (q∘q = q)"; as in 2, it is the
   orthogonality at the target level only. Harmless.

## Part A: the eight definitions

Each entry compared with the source and with `scratch/defs-refinement.lean`, symbol by symbol. No difference changes the meaning.

- `puncture-off-diagonal`. Source q(X) = X − Σ_τ P_τXP_τ, the left projection of the target level and the right one of the source
  level (the upstream review states this explicitly). DB: q(Y) = Y − Σ P′_τYP_τ. Lean: `Y - ∑ i, P' i ∘L Y ∘L P i` with `P` on the
  source and `P'` on the target, and every use passes `(T.proj l.castSucc) (T.proj l.succ)` in that order. Agrees.
- `refinement-tower`. Field by field:
  - K_k finite-dimensional: K_l = K_{N_l} is a finite ring. In the source.
  - `gen` self-adjoint: D_l = D_{N_l}(h). In the source.
  - `emb` with V†V = 1: "puncture-preserving isometries V_l : K_{l−1} → K_l". In the source. The index is shifted: Lean `emb l`
    goes from `l.castSucc` (level l) to `l.succ` (level l+1). That is the source's V_{l+1}. It is consistent in every entry.
  - `proj`: self-adjoint, idempotent, mutually orthogonal, Σ = 1. These are the puncture (sector) projections of the ring. The
    source assumes them without stating them. Σ_τ P_τ = 1 is used: it gives q(Y) = 0 for intertwining Y in the second component
    of d₂d₁ and the third of d₁d₀.
  - `gen_comp_proj`, `emb_comp_proj`: "puncture-diagonal" D and "puncture-preserving" V (used in ⟨1⟩2: "D, D′, V, Ḋ are
    puncture-diagonal"). In the source.
  - `response`: ℝ-linear U → B(K_k), self-adjoint values that commute with every projection. Source: Ḋ_n(u) =
    n(S_n(u) − ⟨Ω_n, S_n(u)Ω_n⟩). It is self-adjoint for a Hermitian density, and it is used as self-adjoint in ⟨1⟩2 (the Ḋ terms
    cancel in V*X − X*V only if Ḋ* = Ḋ). It is puncture-diagonal by the source's ⟨1⟩2. Not stronger than the source.
  - `density` with Ḋ_k(h) = D_k: source ⟨1⟩1, "Ḋ_l(h) = D_l". The upstream review confirms it on the domain of finding 1.
  - `div` with Ḋ_k(∂b) = 0: source ⟨1⟩1, "its translates sum to zero". It is confirmed in the same way.

  The source uses nothing that the structure lacks. In §6 the sizes N_l, their evenness and their order enter only the
  instance, not the algebra. In the tower there are no sizes at all, which is more general.
- `refinement-defect`. Source E_l = D_lV_l − V_lD_{l−1}. DB/Lean: E_l = D_{l+1}V_l − V_lD_l
  (`gen l.succ ∘L emb l - emb l ∘L gen l.castSucc`). The same after the shift.
- `deformation-cochains-0`. Source: t ∈ ℝ, b ∈ 𝒫_{k−1}, α_l* = −α_l, puncture-diagonal, [α_l, D_l] = 0, one α per level
  0…L. DB and Lean write "puncture-diagonal" as α_kP^k_τ = P^k_τα_k for all τ. With a complete orthogonal family the two are
  equivalent: α = Σ_σ P_σαP_σ gives P_τα = P_ταP_τ = αP_τ, and conversely commuting gives Σ P_σαP_σ = αΣP_σ = α. It is a
  subspace of the triples, which is right. Degree 1 is the whole space U × Π_l Hom(K_l, K_{l+1}), as in the source ("one density
  change, map changes").
- `deformation-d0`. Source (th + b⊗1 − 1⊗b, (α_lV_l − V_lα_{l−1})_l). DB/Lean (t•h + ∂b, α_{l+1}V_l − V_lα_l). The same, with
  ∂b = b⊗1 − 1⊗b recorded in the tower entry.
- `deformation-d1`. Source (Ḋ_l(u)V_l − V_lḊ_{l−1}(u) + D_lv_l − v_lD_{l−1}, V_l*v_l + v_l*V_l, q(v_l)). DB/Lean:
  X_l = Ḋ_{l+1}(u)V_l − V_lḊ_l(u) + D_{l+1}v_l − v_lD_l, J_l = V_l†v_l + v_l†V_l, Π_l = q(v_l). The signs, the order of
  composition and the levels all agree.
- `deformation-cochains-2`. Source: J_l = J_l* on the coarse space, Π_l = q(Π_l), X_l free. DB/Lean: J_l on K_l
  (`l.castSucc`, the coarse level after the shift) is self-adjoint and q(Π_l) = Π_l. It is a subspace. Degree 3 is the whole
  space Π_l (B(K_l) × Hom(K_l, K_{l+1})), as in the table.
- `deformation-d2`. Source (V*X − X*V − [D_{l−1}, J_l], q(X_l) − D_lΠ_l + Π_lD_{l−1}). DB:
  (V†X − X†V − [D_l, J_l], q(X_l) − D_{l+1}Π_l + Π_lD_l). Lean: `gen l.castSucc ∘L J - J ∘L gen l.castSucc` is [D_l, J_l]
  with the coarse generator, and `- gen l.succ ∘L Π + Π ∘L gen l.castSucc`. Agrees.

Harmless differences: the shift of the step index (documented in the entry), "puncture-diagonal" written as commutation, and
the abstract U, B, ∂, Ḋ with the two facts of ⟨1⟩1 as axioms. Ḋ is only required to be ℝ-linear, without any formula.

A small instance with every field nontrivial and both modules' hypotheses non-vacuous is in `review-1.md` of
refinement-cohomology. It has a nonzero divergence, responses that are not multiples of D, and two punctures.

## Part B: the statements

- `member`: true. J_l is self-adjoint by reversing the adjoint. q(q(v)) = q(v) needs idempotency at both levels and orthogonality
  at the target, and all of these are fields. Not stated in the source as such, but it is needed for d₁ to land in C², which the
  table presupposes.
- `first`: it is the first identity of (8), with l shifted. It needs c ∈ C⁰ (commutation with D for the generator component,
  skewness for J, commutation with P for Π), and `hc` gives exactly this.
- `second`: the second identity of (8). It needs no hypothesis beyond the tower: the Ḋ are self-adjoint (used for the isometry
  component) and puncture-diagonal (used for the puncture component).
- `exact_first` and `exact_second`: "Both vanish at an exact tower". The added sentence that C⁰ → C¹ → C² → C³ is a complex
  follows with `member`. d₀ and d₂ land in spaces without conditions.

Degenerate cases: L = 0 (Fin 0 empty, all families trivial), a zero space K_k, an empty ι (then Σ P = 0 = 1 forces every K_k = 0,
and all statements hold trivially), and U = 0 (then D_k = Ḋ_k(0) = 0). All five outputs remain true as typed.

## Part C: the steps

- ⟨1⟩1–⟨1⟩3 re-derived. ⟨1⟩2 is right: the term τ = σ uses P′² = P′ and P² = P, and the terms τ ≠ σ use P′_σP′_τ = 0.
- ⟨1⟩4 re-derived: ℝ-linearity and the two axioms.
- ⟨1⟩5: the hypotheses of `defect-identities.first_generator` (Commute α₀ D, Commute α₁ D′), `first_isometry` (finite dimension,
  V†V = 1, α† = −α) and `first_puncture` (P² = P, ΣP = 1, VP = P′V, α commuting with the P's) are checked against the verified
  types. All of them are fields of the tower or conditions of C⁰. The left side of `first_generator` is X_l after ⟨1⟩4, with the
  same association (a − b + c − d).
- ⟨1⟩6: `second_isometry` needs finite dimension, D and D′ self-adjoint, V†V = 1 and A, A′ self-adjoint. `second_puncture` needs
  P² = P, ΣP = 1, VP = P′V and D, A, D′, A′ commuting with the P's. All are fields. The verified left sides are literally
  V†X − X†V − (DJ − JD) and q(X) − D′q(v) + q(v)D with X, J, q(v) as d₁ defines them, which matches `T.d2 (T.d1 c)`
  componentwise.
- ⟨1⟩7 and ⟨1⟩8 are immediate.

## Checked

- Re-derived by hand: every definition against §6 of the source (signs, adjoints, order of composition, levels, which spaces are
  subspaces), and the Lean draft against the database, including `l.castSucc` / `l.succ` in every term and the argument order of
  `punctureOffDiagonal`. Also both identities of (8) from the definitions (tE + α_{l+1}E − Eα_l; E†v − v†E; the zero
  components), and q∘q = q.
- Computed (numpy): 200 random towers with levels of dimensions 2, 4, 5, 7, two punctures, block-diagonal self-adjoint D and
  responses, block-preserving isometries with nonzero defect, a divergence direction with zero response, and α_k skew and
  commuting with D_k and the P's. `first`, `second` and `member` hold to 2.4e-13.
- Not checked: that the Lean draft elaborates (taken from the interface note).
