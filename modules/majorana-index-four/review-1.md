# Review 1 of majorana-index-four
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, `module.toml`, outputs: the Lean types start at `hc` and do not bind F, H, c, Ω, j and A. State once that they are
   `{F H : Type u}`, `{c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)}`, `{Ω : F}`, `{j : H →ₗᵢ[ℂ] F}`, `{A : CircleNet H}` with the Hilbert space
   instances. The common universe matters, because `majorana-completely-rational.net` asks it.
2. **nit**, `module.toml`, inputs: `majorana-duality.haag`, `majorana-duality.additive`, `majorana-split.split` and the definitions
   `real-orthocomplement`, `circle-turn-point`, `net-dynamics`, `locally-normal-family`, `local-mobius-net-to-circle-net` are declared but
   never cited in the proof. `majorana-one-particle.standard` occurs only in the remark for Lean. Remove the three modules, or keep them on
   purpose for Lean: the proof takes these properties from `majorana-completely-rational.net`.
3. **nit**, `module.toml`, notes: "Literature: this net has three irreducible sectors, of spin 0, 1/2 and 1/16" identifies the net with the one
   of the literature, and the last line says that no such identification is made. Better: "In the literature the net of this name has ...".
4. **nit**, ⟨1⟩10 and prose: "The arc I₄ may contain ∞". It always does: ∞ is in the complement of the closure of I₁ ∪ I₂, and I₃ is bounded.
   Nothing depends on this.
5. **nit**, order of acceptance: `disjoint-endomorphism-bound` and `intertwiner-slices` are drafts, and `even-index-four` rests on the drafts
   `half-parity` and `index-lower-bound`. This verdict takes their outputs as stated.

No blocker, no major, no minor.
## Checked
**Statements against the definitions.** I compared the four Lean types with the text and with `IsNormalExpectation`, `twoArcAlgebra`,
`twoArcDual`, `IsTransportable`, `IsLocalisedIn` and the database form of `AreDisjoint`.
- `unique`: equality on the dual algebra, for every pair of bounded arcs with disjoint closures. This is right, since values off the dual algebra
  carry no meaning.
- `best`: `IsGreatest` of the set of all real t that some normal expectation has as a bound. So 1/4 is attained, and no expectation has a larger
  constant. With `unique` this is the best constant of the one expectation. The order of quantifiers is right: the pair is fixed first and E is
  inside the set.
- `card`: `Finite ι` is stated next to `Nat.card ι ≤ 4`, so an infinite ι with `Nat.card` zero is excluded. The maps are only asked to be
  transportable, which contains that they are unital, so the zero map is no counterexample.
- `odd`: localised in the given arc I, transportable, and disjoint from the identity.

The text and the types say the same. The module claims no value of the index of Jones or Kosaki, nothing on conjugates and no central charge.
The hypotheses can hold together: `majorana-completely-rational.net` gives such an A for every Fock representation with an even part. The
statement also agrees with the literature on the Ising net, two-interval index 4 and three sectors; so 4 in `card` is probably not
sharp, and the module does not say that it is.

**Change of net, ⟨1⟩2.** The vacuum of A is arbitrary, so A need not be rotation covariant. None of the definitions in (a) to (d) reads the
vacuum fields; all read only `algebras`. The step is used for B and for D, which may be different nets, and is stated for a general C.

**Gaps, ⟨1⟩10 to ⟨1⟩13.** V₁, V₂ belong to the two given arcs and V₃, V₄ to the two gaps. `split-rotation.exists` with inner arc J and outer arc I
sends the space of J to (0,x) and that of the complementary arc of I to (x,0). With J = P and I the complementary arc of Q:
- (P,Q) = (I₁,I₂) gives first component 0 on V₁ and second component 0 on V₂, which are hR₁ and hR₂;
- (P,Q) = (I₃,I₄) gives hR₃ and hR₄ in the same way.

The complementary arc of Q is the complement of the closure of Q, so it contains the closure of P exactly because the closures are disjoint. For
the gaps this is a clause of `majorana-duality.two_arcs`. Taking the complementary arc twice gives Q back (`ProperArc.compl_compl`). No input here
asks for a bounded arc, so ∞ in I₄, or in the complementary arc of Q, does no harm. The defect is summable for every Hilbert basis indexed in
`Type`, so for (eₙ).

Orthogonality: I_l lies in the complement S of I_k, V_l ⊆ MajSp(S), and MajSp(S) is the real orthocomplement of V_k, as I_k is open and so Borel in
turns. Unit vectors: if V_k = 0, the even algebra is the bicommutant of {0}, which is commutative, against
`majorana-even-net.noncommutative`; real scaling is allowed in a real subspace.

**Irreducibility and isometries, ⟨1⟩3 to ⟨1⟩7.** `two-interval-growth.irreducible` needs Haag duality, strong additivity, inner continuity and
the spatial split. The first two are fields of the completely rational vacuum net B. Inner continuity follows from strong additivity and
rotations. The spatial split needs separability, rotations, strong additivity, Haag duality and split, all present. Separability comes from the
heat of B. `split-arc-algebras.isometries` needs a non-scalar element in every arc algebra, which is ⟨1⟩6. The sₙ lie in B(I₁), hence in the
two-arc algebra, with the relations in the form that `even-index-four.bound` and `expectation-basis.exists` ask.

**unique and best, ⟨1⟩9 and ⟨1⟩14.** The basis is one for E₀, with constant 1/4 > 0, and E, E' are compared with E₀, so no bound on E, E' is
needed. I matched all hypotheses of `even-index-four.bound` one by one. N is the bicommutant for V₁, V₂, and M is the commutant for V₃, V₄ by the
last clause of `two_arcs`. t may be any real number.

**card, ⟨1⟩15.** All hypotheses of `disjoint-endomorphism-bound.main` hold for B: separable, rotation covariant, Haag dual, strongly additive and
split. The images of (0,1) and (2,3) are bounded with disjoint closures. n/4 ≤ 1 gives n ≤ 4.

**odd, ⟨1⟩16.** The covariant sector contains the locally normal family on all proper arcs and the unitary on each arc, which is what
`sector-localisation.exists` asks. It gives ρ localised in I and transportable. From Ta = ρ(a)T I rederived Sa = π_J(a)S for S = V*T, and
S*π_J(a) = aS* by taking adjoints at a*. The extension to all arcs is needed, because `two_sectors` excludes only intertwiners on all proper arcs,
and the order of its two steps is right:
- an arc without ∞ in it can have ∞ as an end point, so it need not be bounded, and inner continuity is used first, since arcs compactly inside
  it are bounded;
- then arcs that contain ∞ are generated by arcs that miss ∞, by `arc-generation.generated`.

In both steps the generating arcs lie in J and π_J agrees with π_L on them, as `intertwiner-slices.extend` asks. The direction K → H is that of
the last clause of `two_sectors`. Then S* = 0 and T = VS = 0.

**Irreducibility of the identity and ρ.** The output does not claim it, and the proof does not need it: disjointness is shown for every
intertwiner T directly, not through `disjoint-endomorphism-bound.of_irreducible`. So nothing is missing. `two_sectors` does give irreducibility of
both sectors on all proper arcs, and ⟨2⟩6 and ⟨2⟩7 with π on both sides would carry it to the bounded arcs, if a later module wants it as an output.
