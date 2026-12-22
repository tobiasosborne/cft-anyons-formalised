ACCEPT WITH CHANGES

Reviewer: Claude Opus 5.6, 2026-12-22, independent of the design. Object: `scratch/nets/layer-b-step2/proposal.md` and
`Statements.lean`. Source: cft-anyons `a19ec78`, `research/net-junction.md` (L38) and its review.

I found no contradiction between the hypotheses and no false output. Neither change below repairs a falsehood: C1 makes
D0 usable where L38 §4 needs it, C2 is a rule of AGENTS.md. Both are cheap now and expensive after the entries are used.

Lean evidence, in [Changed.lean](../scratch/review-two-copy/Changed.lean) (both changes applied; the only `sorry`s are the
three design statements; standard axioms):

- `middle_agrees_proved`: the output `middle_agrees`, word for word, proved.
- `base_from_extensions`: `base` for general arcs, proved from two supplied extension diffeomorphisms, without inner continuity.
- `trivial_all`: all hypotheses hold together for the trivial net, and every unitary is then a transition.

## Required changes

**C1. State D0 on the parameter set, not on all of ℝⁿ.** The draft asks for `F` smooth on the whole of `ℝⁿ × ℝ`. The
two-parameter family of L38 §4, `f(t) = r·F_{r'/r}(t/r)` on `0 < r' ≤ r ≤ 1/128`, is singular at `r = 0`. It satisfies the
draft only after a cutoff in the parameters near each point, which every consumer would have to repeat. Replacement:

```lean
/-- (D0) Strong continuity modulo phases, tested along smooth finite-dimensional families: if the maps
`h s`, `s ∈ S`, have lifts `F s` that are jointly smooth at every point of `S × ℝ`, then `|⟨η, U (h s) ξ⟩|` is continuous in `s`.
Proposed db: circle-net-projective-continuity. -/
def IsProjectivelyContinuous (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ → ℝ) (h : S → circleDiffeoGroup),
    (∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t)) →
    (∀ (s : S) (t : ℝ), (h s).val (circleTurnPoint t) = circleTurnPoint (F s t)) →
    ∀ ξ η : H, Continuous fun s : S ↦ ‖inner ℂ η ((U (h s) : H →L[ℂ] H) ξ)‖
```

This implies the draft form (checked in Lean). It is still a consequence of the source hypothesis (answer 3).

**C2. No public helper `placements`.** It is a public `def` that no database entry names. Inline it:

```lean
/-- The von Neumann tensor product: the bicommutant of the two families of placements `a ⊗ 1`, `a ∈ M`, and
`1 ⊗ b`, `b ∈ N`. Proposed db: von-neumann-tensor-product. -/
noncomputable def vonNeumannTensor (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    VonNeumannAlgebra (H ⊗̂ K) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ
    ((fun a ↦ HilbertTensor.map a 1) '' (M : Set (H →L[ℂ] H)) ∪
      (fun b ↦ HilbertTensor.map 1 b) '' (N : Set (K →L[ℂ] K))) : Set (H ⊗̂ K →L[ℂ] H ⊗̂ K))
  centralizer_centralizer' := by
    let B := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ
      ((fun a ↦ HilbertTensor.map a 1) '' (M : Set (H →L[ℂ] H)) ∪
        (fun b ↦ HilbertTensor.map 1 b) '' (N : Set (K →L[ℂ] K))) : Set (H ⊗̂ K →L[ℂ] H ⊗̂ K))
    change (B : Set (H ⊗̂ K →L[ℂ] H ⊗̂ K)).centralizer.centralizer = ↑B
    simp only [B, StarSubalgebra.coe_centralizer_centralizer,
      Set.centralizer_centralizer_centralizer]
```

`star_mem_placements` and `star_placements` go too. The carrier formula `coe_tensor` in Changed.lean replaces them.

**Database text, no Lean change.** `entries.md` is behind the design. `circle-net-spatial-split` must lose "and open
complement". Entries for `circle-net-projective-continuity` and `two-copy-transition` are missing.

## Remarks

- R1. `HasTomitaAt` is an instance of a theorem, so it restricts no net. Its database entry should say that it stands for
  T4 and disappears once T4 is in Lean.
- R2. The arcs of `HasTomitaAt` are written `-(1/128), 1/128`, those of `IsTwoCopyTransition 0 (1/128)` are
  `0 - 1/128, 0 + 1/128`. They are equal but not syntactically. One rewriting lemma for `ofTurnIoo` is needed.
- R3. Prove `base` in the general form of `base_from_extensions` and specialise. The numbers then occur only in the geometry.
- R4. Item 5 of the proposal deserves its own lemma: from D0, a strongly measurable `V` on a Borel parameter set with
  `V s = z_s U(h s)`. L38 §4 (two parameters) and L39 §2 (parameters: gaps) use it again.

## Answers

**1. Consistency.** No contradiction found.
- D3 at the identity gives `U 1 = z·1`. D2 at the identity (empty support) asks `U 1 ∈ A(I)` for every `I`. These agree.
- D1 for every proper arc: proper arcs have a complement with interior, and homeomorphisms preserve them. The circle minus
  a point is not an arc, so no global algebra enters.
- `U` against `R`: no hypothesis relates them. For an irreducible net `R x` and `U(rot x)` differ by a phase, which D3
  allows. `R 1 = 1` constrains `R` only, so a nontrivial cocycle of `U` is harmless.
- Finite dimension: `H ≅ H ⊗ H` and the unit vacuum force `dim H = 1` or `dim H = ∞`. For `dim H = 1` all hypotheses hold.
- Expected nontrivial models: chiral completely rational nets, and time-zero nets of full theories. Upstream
  `haagerup-vector.md` §3 argues the covariance for the diagonal net. I did not verify any nontrivial net in detail.

**2. Spatial split.** It says what the literature gives, for exactly the pairs of arcs it gives it for.
- `closure I₁` and `closure I₂` are disjoint iff `closure I₁ ⊆ I₂.compl`, the condition under which T2 supplies a type I factor.
- T2 with locality gives `A(I₁) ∨ A(I₂) ≅ A(I₁) ⊗̄ A(I₂)`. `Ω` is cyclic by isotony, and separating by locality against an
  arc in the complement. `Ω ⊗ Ω` is cyclic and separating for the tensor product. T1 makes the isomorphism spatial.
- Dropping the clause is right: two disjoint nonempty closed sets do not cover a connected space (proved in Changed.lean).
- T1 and T2 are blessed, and their hypotheses are met by a net with intermediate type I factors and a cyclic separating
  vacuum. `HasTomitaAt` is T4. `IsHaagDual`, `LocalImplementers`, D0 and `IsRotationCovariant` are not conclusions of any
  entry in `nets.toml`. They are hypotheses on the supplied net and must be shown as such.

**3. D0 to D3 against the source.**
- D2: L38 says "support compactly in I". On the circle this is `closure {moved points} ⊆ I`. Same.
- D3 is multiplicativity in `PU(H)`. Same.
- D0 follows from strong projective continuity on Diff⁺ with the C^∞ topology. Let `s_k → s` in `S`. Each `F s`, `s ∈ S`,
  differs from an increasing lift of `h s` by a continuous integer-valued function, hence by a constant. So it is a
  degree-one diffeomorphism lift. By compactness of `[0,1]` all `t`-derivatives of `F s_k` converge uniformly to those of
  `F s`. So `h s_k → h s`, and `|⟨η, U(·)ξ⟩|` is continuous on `PU(H)`. Openness or connectedness of `S`, the values of
  `F` off `S`, and `n = 0` play no role. The argument uses only derivatives at points of `S × ℝ`, so it covers C1.
- For a coarser topology on Diff⁺ (C^k, Sobolev) the hypothesis on the net is stronger, and D0 follows as well.
- Conversely D0 is not weaker than the source: a convergent sequence in Diff⁺ has a rapidly convergent subsequence, which
  lies on a smooth curve (special curve lemma, from memory), and Neeb Prop. 4.1(a) says these functions generate the
  topology of `PU(H)` (read in `refs/neeb`; T5 records only part (b)).
- Borel phase, item 5: correct. With `B(η,ξ) = ⟨η,Uξ⟩`, polarising `|B|²` in `η` gives `conj B(η,ξ)·B(η',ξ)`, then in `ξ`
  gives `conj B(η,ξ)·B(η',ξ')`, all continuous in `s`. On the Borel set where `(i,j)` is the first pair of a dense
  sequence with `B(ξᵢ,ξⱼ) ≠ 0`, put `V = conj B(ξᵢ,ξⱼ)/|B(ξᵢ,ξⱼ)|·U`. These sets cover the parameters because
  `U ≠ 0`. `V` is weakly Borel, hence strongly measurable for separable `H`. T5 is not needed.

**4. The trivial net.** All hypotheses hold, and `IsTwoCopyTransition` holds for every `W : ℂ ≃ ℂ ⊗̂ ℂ` (`trivial_all`). So
`base` is true with `W = lid.symm`. `middle_agrees` is true. `family` is true with `W x r = W₀`, given the path `h`.
`HasTomitaAt` uses the right instance, `M = A(J')`: the middle commutes with two copies of `A(J')`, and the other side is
`A(J')' = A(J)`. With `M = A(J)` it would be an equivalent hypothesis under Haag duality (checked in Lean), so the choice
costs nothing. It has no content beyond T4. Only the inclusion `(M ⊗̄ M)' ⊆ M' ⊗̄ M'` is used, the other is elementary.

**5. circleDiffeoGroup.** It is Diff⁺(S¹).
- `circleTurnPoint` is `t ↦ e^{2πit}` followed by the inverse Cayley map. It is a smooth covering for the smooth structure
  carried over from the circle. `∞` is the turn `1/2` and is not special.
- An orientation-preserving diffeomorphism lifts to a smooth increasing `f` with `f(t+1) = f(t)+1`, with smooth inverse.
  Conversely such an `f` descends to a smooth map with smooth inverse of degree one.
- "Smooth" means smooth in turns, not in the real chart at `∞`. The two agree because the Cayley map is a diffeomorphism
  of the projective line onto the circle.
- Paper argument only. The draft examples in LocalImplementers.lean (rotations in, inversion out) agree with it.

**6. The outputs.**

*The explicit map.* `F_s = (1-s)ρ + s·id` has derivative `≥ s > 0`, so it is a diffeomorphism lift, smooth in `(s,t)`. `ρ`
exists: on `[a,u]` its derivative must be 1 near `a`, 0 near `u`, nonnegative, with integral `c - a ≥ u - a`. This is
possible because `u ≤ c`, and likewise on `[v,b]`.
- Dilation: `s = 128 r ∈ (0,1]`, `F(t) = 128 r t` on `[-1/128, 1/128]`, identity near `±1/8`, `F = id` at `r = 1/128`.
- `g₁`: `F(3/4) = (1/96)(3/4) = 1/128`, `F(-1/128) = -1/128`, identity on `[7/8, 127/128]`, and `7/8 ≤ 1 - 1/128`. So
  `(3/4, 127/128) ≡ (-1/4, -1/128)` goes onto `(1/128, 127/128)`, the complement of `J`. The closed support lies in
  `(-1/128, 7/8)`, which is disjoint from the left shoulder `(7/8, 127/128)`.
- `g₂`: `(a,b) = (-7/8, 1/128)`, `u = -3/4`. `F(-3/4) = -1/128`. Mirror image, all conditions hold.

*base.* `W = (U g₁ ⊗ U g₂) W_split`. On a shoulder `U gᵢ` commutes with the algebra by D2 and locality. For `a ∈ A(J)` the
split image commutes with `A(K₁) ⊗ 1` and `1 ⊗ A(K₂)`. After conjugation it commutes with both copies of `A(J')` by D1.
Tomita and Haag duality at `J` finish. Inner continuity is not used. Proved in Lean, up to the existence of `g₁, g₂`.

*family.* `W 0 r = (V_r ⊗ V_r) W₀ V_r*` with `V` from answer 3, `V = 1` at `r = 1/128`, and
`W x r = (R x ⊗ R x)(W 0 r) R(-x)`.
- Shoulders: `h_r` maps `(-1/8, -1/128)` onto `(-1/8, -r)`. For `a ∈ A((-1/8,-r))`, D1 puts `V*aV` in the old shoulder, `W₀`
  gives `V*aV ⊗ 1`, and the output conjugation gives `a ⊗ 1`. The right side is the same.
- Middle: D1 in the input, and `V ⊗ V` carries `A(J) ⊗̄ A(J)` onto `A(h_r J) ⊗̄ A(h_r J)`.
- Centre `x`: covariance of `R` and `mobiusRot_smul_ofTurnIoo`.
- Exact covariance: `W (x+u) r · R u = (R(x+u) ⊗ R(x+u)) W 0 r R(-x) = (R u ⊗ R u) W x r`.
- Measurability in `(x,r)`: products of strongly measurable families of contractions on separable spaces. `V*` is
  measurable because it is weakly so. `V ⊗ V` is checked on elementary tensors.
- `h r = 1` and `W 0 r = W₀` at `r = 1/128`: changing `V` at one point keeps it measurable, and `U 1` is a scalar.
- The phase formula holds with `z` the phase of `V_r`. No split, duality, Tomita or inner continuity is needed.

Paper argument only. The measurability is the longest part of the Lean work.

*middle_agrees.* `k⁻¹g` fixes `J` pointwise, so its implementer commutes with `A(K)` for `K ⋐ J` by D2 and locality, and with
`A(J)` by inner continuity. D3 does the rest. Proved in Lean.

*Against L38.* The outputs contain (2) and all of the last paragraph of §2. Period one in `x` follows from covariance at
`u = 1` and `R 1 = 1`.
- §3 uses the shoulders and the middle only. Both are there.
- §4 (4): apply `middle_agrees` with `g = f ∘ h_r` and `k = h_{r'}`, which agree on `J` by the dilation formula. The phase
  formula turns this into the statement about `W 0 r'`. For a centre `x`, rotate.
- §4 insertion needs `W x r` Borel in `(x,r)`. It is there.

Not in the outputs, and to be built by the module that needs it: the shrinking map `f` with its phases (C1, R4),
measurability of `(W x r)⁻¹` (weak measurability gives it), and joint smoothness of `r ↦ h r`. L38 does not use the last one.
The upstream review says the phases can be chosen continuous. The output says Borel, as L38 does.

**7. Mathlib, use, names.**
- `CircleDeg1Lift` exists (monotone degree-one lifts, no smoothness). Not a replacement, but its API may help with
  `f(t+1) = f(t)+1`. I found no von Neumann tensor product and no projective unitary group in Mathlib v4.36.0 (text search).
- `LinearIsometryEquiv.conjStarAlgEquiv` is the right notion for `a ↦ WaW*`, and `conjStarAlgEquiv_ext_iff` handles phases.
- The proof arguments `h₀ h₁` of `IsTwoCopyTransition` are harmless (proof irrelevance), but every use has to supply them.
- `HasTomitaAt` would be easier to find as `HasTensorCommutantAt`. A matter of taste.

## Not checked

- The existence of `ρ`, `g₁`, `g₂`, `h` in Lean, and `family` in Lean.
- That a concrete nontrivial net satisfies the hypotheses together.
- Of the literature, I read only Neeb Prop. 4.1 and Longo Lemma 7.1.2. For T1 and T4 I relied on `nets.toml`.

`Statements.lean` and the four example files elaborate as delivered, the example files without `sorry`.
