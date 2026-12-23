# Review 1 of sector-conjugate
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (xhigh). 2026-12-23.
Verdict: ACCEPT

No blocker, no major, no minor. The statement survives every attempt to break it, and each step was re-derived.
`audits/2026-12-23-sector-conjugates-review.md` was not read.

## Findings
1. **nit**, `module.toml`: the input `proper-circle-arc` is never cited in `lamport.tex`. Drop it, or cite it at ⟨1⟩5⟨2⟩6.
2. **nit**, names: in the Lean type of of_isometry `K` is the arc of η, in the proof `K` is the arc next to I and the arc of η
   is N. In `conj_core` `T, R, R'` are X, Y, Z of the proof, while R, R' of the output are xZ and ρ(x)X. So `R'` of
   `conj_core` goes into the output `R`, and `T` into the output `R'`. The Lean prover should rename before starting.

## Is of_isometry too strong?
No. Three things carry it, and they are all in the hypotheses.

- **Transportability and disjoint arcs replace the second isometry.** For endomorphisms of a single algebra, one isometry in
  (id, ρη) says nothing about ηρ. Here ρ and σ₀ commute on B, because their arcs are disjoint. So X is in (id, ρσ₀) and in
  (id, σ₀ρ) at once.
- **The danger is a vanishing statistics parameter.** The number to fear is X*σ₀(u)X, with u the transporter from ρ to τ. It
  is s = X*Y in the proof, and infinite statistics would be s = 0. The proof excludes it: Y lies in A(K) and commutes with
  A(I), so s = 0 gives Y*yX = yY*X = 0 for y in A(I), and A(I)XH is total. This is a real argument and not a hidden
  hypothesis. For the uncut η the parameter could not be treated this way, since A(I)T₁H need not be total. The cut by p is
  what makes it work.
- **The cut needs no type III, no split property and no separability.** 1 ≲ p' inside A(L) comes from T' itself, as p'T' = T'.
  Bernstein's theorem for the pair (j*T', j) then gives 1 ~ p', and duality on the line puts the result into A(L).

Irreducibility of the net is not a hidden hypothesis, it follows. An x with xa = ax on B is an intertwiner from ρ to ρ, so
it is scalar.

## Attempts to break the statement
- ρ an automorphism, η = ρ⁻¹ or η = ρ⁻¹ ⊕ ψ: p cuts out the part ρ⁻¹, s is a unitary times a number of modulus 1.
- ρ² = id ⊕ ψ, η = ρ: ρη is reducible, which does no harm. σ₀ is equivalent to ρ. s*s = c is not 1 in general, and only
  c ≠ 0 is used. The factor 1/c in Z is needed and is there.
- Reducible ρ: for ρ = id ⊕ δ with δ of infinite statistics and η = id there is an isometry in (id, ρη) and no conjugate. So
  the hypothesis on ρ is needed. It is used in ⟨1⟩1 (ii), at ⟨2⟩4 and ⟨2⟩8. The proof breaks exactly there.
- Infinitely many sectors: nothing counts sectors or sums over them. If an irreducible sector of infinite statistics exists, the
  statement says that no transportable η has an isometry in (id, ρη). That is a consequence and not a contradiction. circle is
  then empty for such a net, since it does not have charge cancellation.
- η with infinitely many or continuously many summands: η is used only through p and η₁ on B. No decomposition is made.
- Trivial net on ℂ: hypotheses and conclusion hold with the identity and 1. If all arc algebras are scalar, the hypothesis on ρ
  forces dim H = 1. H = 0 is excluded by the unit vacuum vector, which `conj_core` needs as `Nontrivial H`.

## Checked
- **Arcs.** I = (a₀,b₀) and K = (b₀,b₀+1) are disjoint and touch. Every use needs only that they are disjoint: ρ = id on A(K),
  endomorphisms in K are the identity on A(I), A(I) and A(K) commute, and comm. No closure is used. L₁ and L₂ in ⟨1⟩7 touch as
  well, and only ρ'(p') = p' is used of them. C, L and J may meet I and K, and the proof allows for it.
- **Domains.** Each operator inside ρ, η, η₁, η', ρ', σ₀, τ or σ lies in B: v (⟨1⟩4 and ⟨1⟩7), p, p', w, w*, X, u, Y, s, Z, xZ,
  σ₀(X), x, ρ(x)X. T, T₁ and T' are never arguments. The maps are multiplicative only on one A(J) at a time, and ⟨1⟩3 supplies
  a common J for any two elements.
- **p.** Both cases of ⟨1⟩5 were re-derived. For L disjoint from I, which may meet K, η₁(a)yT₁ = yη₁(a)T₁ = yρ(η₁(a))T₁ = yT₁a.
  This uses comm for a in A(L) and ρ(a) = a.
- **From small arcs to all bounded arcs.** ⟨1⟩5⟨2⟩6 meets the hypotheses of `off_finite`: F is finite, L ranges over the proper
  arcs in J that miss F, and both η₁ and Vη₁(·)V are locally normal on {J}. V is a fixed unitary, so normality in the sense of
  the database (strong continuity on bounded sets) passes over. The same holds for σ_L with w_L.
- **⟨1⟩7.** Intertwining of T' and of j for a and for a*, as `intertwiner-bernstein.main` asks. S does not depend on J and a. σ_L
  has the clauses of `IsLocalisedIn`, multiplicativity through p.
- **⟨1⟩8 to ⟨1⟩11.** w*w_L and w_L*w are inverse to each other, X is in (id, ρσ₀), Y in (id, σ₀τ), Y in A(K) by ⟨1⟩3(d).
- **⟨1⟩12.** The hypotheses of `conj_core` were compared one by one with (i) to (vi) and are all supplied. The file compiles
  today with the axioms propext, Classical.choice and Quot.sound only. The paper version ⟨1⟩1 was also followed by hand.
- **Order of products.** R is in (id, σρ) and R' in (id, ρσ), so R'*ρ(R) is in (ρ, ρ) and R*σ(R') in (σ, σ), as it must be.
  ⟨1⟩13 was recomputed: Z*σ₀(ρ(x)) = xZ* and R*σ(R') = xZ*σ₀(X)x* = 1.
- **main.** Strong additivity, split and one pair with finite index are the three fields of `IsCompletelyRational`. Local
  implementers are clause (i) of diffeomorphism covariance. The rotation group with period one turn is already in
  `lean/CftAnyons/Defs/CircleNet.lean:296`. Inner continuity, Haag duality, the index for all pairs and charge cancellation come
  from four verified modules whose hypotheses are met. Uniqueness of the vacuum is not needed. circle asks for nothing else.
- **Interface.** The three statements in `lamport.tex` agree word for word with `module.toml`, the Lean types say the same, and
  every reference is a declared input. `prose.tex` gives the same argument.
