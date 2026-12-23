# Review 1 of reeh-schlieder
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

The three outputs are true for the hypotheses of `LocalMobiusNet`, and every step of the proof holds. One sentence of the
notes in `module.toml` is false as it stands.

## Findings
1. **minor**, `module.toml`, notes, "The ultralocal net of the library is no counterexample …: its vacuum is not cyclic for the
   arcs, and it is not Möbius covariant." The last clause is false if covariance is read without the energy condition. The group
   acts on L² of the circle by the half-density unitaries (u(g)f)(x) = |(g⁻¹)′(x)|^{1/2} f(g⁻¹x). Their second quantisation is a
   strongly continuous representation of PSL(2,ℝ), fixes the vacuum e(0) and carries the algebra of I to that of gI. Only positive
   energy fails: the rotations have all integer weights on the one-particle space. Repair: "it is not Möbius covariant with
   positive energy", the wording of `ultralocal-code` and `ultralocal-example`. The corrected sentence says more: this net satisfies
   every other axiom of `local-mobius-net`, so cyclic_separating is false without positive energy.
2. **nit**, `module.toml`, notes, counterexample to continuation. The hypothesis is a representation of PSL(2,ℝ), not of the
   rotations alone. Add that the rotations of functions extend to it by the same half-density unitaries. The example is right.
3. **nit**, `module.toml`, notes, first sentence. Ruling 1 of `briefs/goals-2026-12-23.md` names G1, G4 and G6, not G5. If the
   advisor extended it to G5, say so in the brief or name the place.
4. **nit**, step <1>5 and the inputs. The step uses the translations (`net-mobius-translation`) and g(I′) = (gI)′
   (`net-mobius-arc-action`, also behind gJ in <1>4). Neither is cited or an input. Add both before the interface is locked.

## Checked
**Statements.**
- Trivial net on ℂ: cyclic and separating, algebras scalar, so nonscalar needs finrank ≠ 1. finrank is 0 in infinite dimension,
  and H ≠ 0 because ‖Ω‖ = 1, so finrank ≠ 1 says exactly that the dimension is not 1.
- Several invariant vectors: for A₁ ⊕ A₂ with vacuum (Ω₁+Ω₂)/√2 the algebras A₁(I) ⊕ A₂(I) are cyclic and separating. With the
  diagonal algebras the global algebra is not cyclic, so this is no net in our sense.
- Algebras that do not depend on the arc: locality for disjoint arcs makes them commutative. ℂ² acting on ℂ² with U = 1 and
  Ω = (1,1)/√2 is a net, and all outputs hold for it. The scalars on ℂ² fail the axiom of the cyclic vacuum.
- No step uses separability of H, additivity or uniqueness of the vacuum.
- Positive energy: `HasPositiveRotationEnergy` excludes the weights n < 0 for U(R(θ)) = e^{inθ}. With `rotation-weights.dense` only
  e^{inθ}, n ≥ 0, occur, and |e^{inz}| = e^{-n Im z} ≤ 1 in the upper half-plane. The sign is the right one.

**Types.** I read them against `LocalMobiusNet`, `toCircleNet`, `HasCyclicSeparatingVacuum`, `mobiusRot` and
`rotationWeightSpace`; they say what the statements say. The three output types also elaborate in Lean, with `sorry` as proof, in a
scratch file outside the repository. The hypotheses `hcyc` and `hJ` of `correlation-length-bound.length` and
`circuit-depth-bound.depth` (branch `t3/criticality`) are what cyclic_separating and nonscalar give.

**Proof.**
- <1>1: orthogonality with θ = π/(m−n); absolute summability from Σ‖ξₙ‖² and Σ‖ηₙ‖²; the inner product is linear in the second place.
- <1>2: Re (ε+iz)² = (ε−y)² − x² = −2y(ε−y) on the half circle, also checked numerically. On the diameter g = 0, at ±ε by
  continuity. At iy the factor is e^{λ(ε−y)²}, which tends to infinity. The points iy, 0 < y < ε, accumulate at iε/2, inside the
  open half-plane.
- <1>3: uniform convergence on the closed half-plane gives continuity at real points, the bound and holomorphy inside.
- <1>4: U(k_t)bΩ = U(k_t)bU(k_t)⁻¹Ω needs the invariance of Ω under all of PSL(2,ℝ), which is an axiom. The matrix element is
  ⟨U(g)⁻¹ξ, V(t)U(g)⁻¹bΩ⟩: one real variable and two fixed vectors. The ε depends on J, I and g only.
- <1>5: tan(π(½−ℓ)) = s with ½−ℓ in (−½,½), so (s,∞) is the turn arc (½−ℓ,½). Adding b−½ gives (a,b). The rotation by π adds ½,
  and (½,1) is the interior of the complement of (0,½). The sign of the rotation matrix was checked numerically.
- <1>6: q ∈ K′, p ∈ I with p ≠ q, J around p with closure in I∖{q}, J₂ around q with closure in J′∩K′. Nothing is assumed on the
  position of I and K. The choice works for overlapping, equal and complementary arcs and for I ∪ K the whole circle. Then
  K ⊆ J₂′, because K is open and disjoint from J₂, and the inclusions of the N run in the stated direction.
- <1>7: aξ ∈ N_K for ξ ∈ N_K, a ∈ A(K), by the adjoint. All N_K are equal, so Π commutes with the union of the A(K), hence with its
  bicommutant, the set in the axiom. ΠΩ = 0 because 1 ∈ A(I).
- <1>8 and <1>9: separation from cyclicity for I′ and locality; ℂΩ is closed.
- The counterexample in the notes: for two bumps at opposite points the matrix element of the rotation is 0 for small θ and not at
  θ = π (computed).
