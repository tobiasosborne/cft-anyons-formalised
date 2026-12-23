# Review 1 of disjoint-endomorphism-bound
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, notes of `module.toml`: "the zero map …, which is disjoint from every map" is false. On H ≠ 0 the zero map is not disjoint from
   itself (T = 1). It is disjoint from every unital map, in particular from every representation. The remark in `lamport.tex` is right; copy it.
2. **nit**, interface: the input `finite-index` is not used, as the remark says. Drop it, or say in the notes that it is there for the import.
   `loewner-order` is used in the statement and not declared.

No blocker, no major, no minor.
## Checked
**Statement of *of_irreducible*.** True if one or both spaces are zero: T = 0 then. If both are zero, the hypothesis on V fails, so the case is
empty. Both irreducibility hypotheses are used, one for T*T and one for TT*. The Lean type agrees with the text; V is a `≃ₗᵢ`, a unitary
between different spaces.

**Statement of *main*, degenerate cases.**
- Zero space: excluded by the vacuum of norm one.
- Scalar arc algebras: one scalar arc algebra makes all of them scalar, all ρ_i agree there, 1 intertwines any two of them, so there is at
  most one member, and c ≤ 1.
- c > 1: contradicts c1 ≤ E(1) = 1, so the hypotheses are empty. The statement stays true.
- Empty family: n = 0. Infinite family: excluded, and the Lean type says `Finite ι` separately, which is needed because `Nat.card` of an
  infinite type is 0.
- Zero map: not transportable, since uρ(1) = ρ'(1)u = u ≠ 0. With only "pairwise disjoint" the bound would fail: {id, 0} with c = 1.
- The hypotheses can be met: the trivial net on ℂ with E = id, c = 1 and the family {id}.

The Lean type agrees with the text: E goes from `twoArcDual` onto `twoArcAlgebra`, and `Pairwise` gives both orders of a pair. I read
`twoArcDual`, `twoArcAlgebra`, `IsTransportable`, `IsLocalisedIn`, `IsBounded` and `IsNormalExpectation` in Lean. `AreDisjoint` is not yet
in the library; I read its `lean_form`.

**Directions, ⟨1⟩2 to ⟨1⟩7, rederived.** uρ = ρ'u and wρ = σw give ρu* = u*ρ' and v = wu*, vρ' = wρu* = σv.
Disjointness: Tρ_i' = ρ_j'T gives (u_j*Tu_i)ρ_i = ρ_j(u_j*Tu_i), which is the direction of `AreDisjoint (ρ i) (ρ j)`.
v ∈ M: for K bounded and disjoint from both arcs, ρ'(a) = a = σ(a), so va = av; this is `mem_twoArcDual_iff`.
On A(I₁), σ_i(a) = a because I₁ is bounded and disjoint from I₂. So v_jρ_j'(a) = av_j and ρ_i'(a)v_i* = v_i*a, and x = v_i*v_j satisfies
xρ_j'(a) = ρ_i'(a)x. E keeps this since ρ_i'(a), ρ_j'(a) ∈ A(I₁) ⊆ N. So `vanish` is used with ρ = ρ_j', σ = ρ_i' and disjointness of the pair
(j, i), as the proof says.

**Cited outputs.** I read the Lean statements.
- `spatial-split-from-split-property.main`: separable H, rotations, strong additivity, Haag duality, split property. All are in *main*.
- `intertwiner-slices.vanish`: strong additivity, spatial split, disjoint closures, both maps localised in I₁, E(x) ∈ N. All given.
- `split-arc-algebras.isometries`: separable H, split property, and no arc algebra scalar. The last one is the case assumption of ⟨1⟩9, and its
  negation is the assumption of ⟨1⟩10. No further case is left.
- `split-arc-algebras.scalars`: rotations and strong additivity. Given.
- `index-lower-bound.main`: applied to a finite subset κ, with s_{e(i)} for an injection e, H ≠ 0 by ⟨1⟩8.

**⟨1⟩12.** c > 0 is needed for the finiteness and is a hypothesis. No circularity: ⟨1⟩11 is about finite subsets only.

**Literature.** Compared with Kawahigashi, Longo and Müger, Lemma 13, pp. 13–14 of `refs/klm/math9903104v2.pdf`. The steps up to
E(u*u) = 0 are the same. Their appeal to the inequivalence of the restrictions to A(I₁) ("see above") is proved here in
`intertwiner-slices`. The Jones extension is replaced by the isometries. The description in the notes is right.
