# Do the hypotheses of the north star hold on a known non-trivial net?

By a research worker of the tranche examples (Claude Opus 5.6), 2026-12-22. Object: the structure `IsRationalVacuumNet` in
`t3/lattice-vacuum-limit-draft:modules/lattice-vacuum-limit/draft/Star.lean` and the extra hypotheses of `uniformInverse_chiral_and_full`,
unfolded in `lean/CftAnyons/Defs/`. This is a paper check. Nothing here was built or proved in Lean.

**State: not yet checked by an independent reader. The check goes to `audits/2026-12-22-hypotheses-on-a-known-net-review.md`.**

## Summary

- **Verdict.** I found no field that fails and no two fields that contradict each other. The Virasoro net Vir_{1/2} (the chiral Ising net) satisfies every
  field in the Lean form, by the sources and derivations below. So do all Vir_c with c = 1 − 6/(m(m+1)), m ≥ 3, by one more chain of citations.
- **No field is open** for Vir_{1/2}. Three fields (`spatial`, `rigid`, the continuity in `implementers`) are not in the literature in our form. The bridge is derived here and nobody has reviewed it.
- **Weakest step.** `rigid` for reducible representations. Both arguments given here use the disintegration of KLM, Appendix C, Proposition 56. I read its proof and found no gap, but I have no second source for it.
- **Second weakest.** `additive` for general c < 1 rests on a long chain (Xu, Toledano-Laredo, Longo). For c = 1/2 there is a short direct proof (Böckenhauer, Lemma 4.1), rederived below.
- **Full case.** Derived for the product net Vir_c ⊗ Vir_c. The two rotations have opposite sense, the period is one turn, and the heat is e^{−(L₀⊗1+1⊗L₀)} without the shift −c/12.
- **Negative controls.** The U(1)-current net fails `rigid` (derived), and Vir_c with c > 1 fails `additive` (sourced). So neither hypothesis is empty.

| Field | Status | Main source | Weakest step |
|---|---|---|---|
| `dynamics` | derived | Weiner math/0702704 p. 4; Carpi p. 11 | none, elementary |
| `rotation` | sourced | KL p. 5 (C, D, E) | sense of rotation, checked |
| `irreducible` | sourced | KL p. 6 | none |
| `haag` | sourced | KL p. 6; Longo LN Thm 6.2.3 | none |
| `inner` | derived | five lines below; Longo LN Cor. 6.2.6 | none |
| `additive` | sourced for c < 1; also derived for c = 1/2 | KL Cor. 3.4; Böckenhauer Lemma 4.1 | c < 1: the cited chain. c = 1/2: Vir_{1/2} is the even Majorana net |
| `implementers` | sourced, continuity derived | Toledano-Laredo Thm 6.1.1; KL p. 6–7 | smooth families give C^∞ convergence |
| `split` | sourced, unitary derived | D'Antoni–Longo–Rădulescu Thm 3.2; MTW Thm 5.4 | none |
| `tomita` | sourced | truth `tomita-commutation-tensor` | none, restricts no net |
| `spatial` | derived | truth `type-iii-normal-representation-equivalence` | strong continuity on balls against normality |
| `rigid` | derived, two routes | KLM Cor. 39 and App. B, C; Weiner math-ph/0507066 Cor. 3.9; Böckenhauer Thm 4.4 | KLM Prop. 56, in both routes |
| chiral: `U(rot t) = stripUnitary X t` | derived | KL p. 6 (D) | none |
| full: covariance, time, time-zero net | derived | KL math-ph/0304022 p. 9–10; Longo p. 27 | `rigid` for the product net |

Status words: **sourced** means that a source states the field, up to notation. **derived** means that the argument is given here in full from sourced
statements. **open** would mean a gap; it occurs only in the negative controls and in remarks.

The working copy of `modules/uniform-inverse/Star.lean` on `main` no longer has the fields `inner` and `irreducible`. It states them as consequences of
the other fields. Both forms are covered here.

## Sources and conventions

Short names. KL: Kawahigashi–Longo, math-ph/0201015v3. KLM: Kawahigashi–Longo–Müger, math/9903104v2. Longo: math/0102196v2. LN: Longo, Lecture notes II.
Carpi: math/0306425v1. Weiner-S: math/0702704v2. Weiner-P: math-ph/0507066v1. TL: Toledano-Laredo, math/0106195v1. TL-thesis: math/0409044v1.
Xu-d: q-alg/9704003v1. Xu-c: math/9810035v2. LX: Longo–Xu, math/0309366v3. DLR: D'Antoni–Longo–Rădulescu, math/9810003v1.
MTW: Morinelli–Tanimoto–Weiner, 1609.02196. Bö: Böckenhauer, hep-th/9407079v2. CLTW: Camassa–Longo–Tanimoto–Weiner, 1109.2064v3.
BLM: Bostelmann–Lechner–Morsella, 1105.2781. BDH: Bartels–Douglas–Henriques I, 1302.2604. KL2: Kawahigashi–Longo, math-ph/0304022v1.
BSM: Buchholz–Schulz-Mirbach, DESY 90-040 (scan). Bischoff: 1108.4889. Pages are the printed pages of these versions, or pages of the PDF file where
no number is printed. All were opened for this report; files and links are in `refs/README.md`. Quotes were taken from the text layer of the PDFs. BSM is a scan without a text layer and was
read from the page images.

**Why Virasoro nets.** Every property is stated for them somewhere, and c = 1/2 has a second, explicit description by free fermions. That gives an
independent check of the two hard fields.

**The net.** H is the completion of the irreducible unitary lowest-weight module L(c,0). It is separable and, for c > 0, infinite-dimensional. Ω is its
lowest-weight unit vector and U the projective unitary representation of Diff⁺(S¹) on H.

- KL p. 9: "One can then define the Virasoro net Vir_c(I) ≡ U(Diff(I))′′."
- KL p. 7: "Diff(I) denotes the group of smooth diffeomorphisms g of S¹ such that g(t) = t for all t ∈ I′."
- Carpi p. 10, (28) and (30), gives this and {e^{iT(f)} : supp f ⊂ I}″. He says on p. 11 why they agree, and on p. 10: "in fact one can verify all the other axioms of a conformal net."
- The value m = 2 gives c = 0 and the trivial net. m = 3 gives c = 1/2.

**Arcs.** `ProperArc` is an open connected set in ℝ ∪ {∞} whose complement has non-empty interior. This is the usual class of intervals: S¹ without one
point is not an arc. `compl` is the interior of the complement, the I′ of the sources. An arc may contain ∞ or have ∞ as an end point. `IsBounded` means
that ∞ is not in the closure, so the arc is (a,b) with a, b real.

**Chart and sense of rotation.** The library uses C(x) = (1+ix)/(1−ix) = e^{2i arctan x}, which is increasing in x and has C(∞) = −1. KL and KLM also place ∞
at −1. `mobiusRot θ` acts on the circle by z ↦ e^{iθ}z, and U(mobiusRot θ) = e^{iθL₀} with L₀ ≥ 0. If a source used the opposite sense, one would
reflect the net: B(I) := A(I*) with U_B(g) = U(rgr) has the opposite sense and all other properties. No field below uses more than one sense at a time.

**Standing facts (S).** For a Möbius covariant irreducible net, LN Theorem 6.2.2 (p. 88) and Theorem 6.2.3 (p. 89) and KL p. 6 give:
(S1) Ω is cyclic and separating for every A(I). (S2) Bisognano–Wichmann: "U(Λ_I(2πt)) = Δ_I^{it}, U(r_I) = J_I". (S3) "This immediately implies Haag
duality: A(I)′ = A(I′)". (S4) The A(I) "are III₁-factors (unless A(I) = C identically)". (S5) Ω is, up to multiples, the only U-invariant vector.

---

## 1. `dynamics`

**Lean.** ‖Ω‖ = 1; 0 ≤ X ≤ 1 as operators; X is injective; XΩ = Ω; if Xξ = ξ then ξ is a multiple of Ω; for every real t > 0 the extended trace norm
of X^t is not ⊤; R(x)X = XR(x) for every real x. The extended trace norm is a supremum over finite sums. For a positive operator it is the trace.

**Argument.** Take X := e^{−L₀}.
1. L₀ is self-adjoint, L₀ ≥ 0, L₀Ω = 0. So 0 ≤ X ≤ 1, X is injective, XΩ = Ω.
2. L₀ has eigenvalues in {0, 1, 2, …}. Weiner-S p. 4: "Ker(L₀ − h1) is one-dimensional", here with h = 0, and "the dimension of V_(h+n) is smaller than or equal to the number of partitions of n". So ker(X − 1) = ker L₀ = ℂΩ.
3. For t > 0: Tr X^t = Σ dim V_n e^{−tn} ≤ Σ p(n) e^{−tn} = ∏_{k≥1} (1 − e^{−tk})^{−1} < ∞. The product converges because Σ e^{−tk} < ∞.
4. X^t in Lean is the real power by functional calculus, which is e^{−tL₀}. It is positive with a finite trace, so its extended trace norm is that trace.
5. R(x) = e^{2πixL₀} is a function of L₀ and commutes with X.

**Status: derived.** Agrees with Carpi p. 11: "the finiteness of the (vacuum) Virasoro characters χ(t) := Tr(t^{L₀}) for every t ∈ (0, 1)".

**Traps.** Every t > 0 is needed, not only t = 1: covered. The generator is L₀ and not L₀ − c/24: with the shift, XΩ = Ω fails.

## 2. `rotation`

**Lean.** R : ℝ → U(H) with R 0 = 1, R(x+y) = R(x)R(y), R 1 = 1, x ↦ R(x)ξ continuous for every ξ, R(x)Ω = Ω, and
R(x)A(I)R(x)* = A(mobiusRot(2πx)·I) for every real x and every arc I.

**Argument.** R(x) := U(mobiusRot(2πx)). KL p. 5–6, axioms C, D, E: "a strongly continuous unitary representation U of PSL(2, R)" with
"U(g)A(I)U(g)* = A(gI)" and a U-invariant unit vector Ω. In PSL(2,ℝ) the rotation by 2π is the class of −1, the identity, so R 1 = 1. In the library this
passage is proved for every `LocalMobiusNet` (`LocalMobiusNet.toCircleNet_isRotationCovariant`).

**Status: sourced.** **Traps.** The period is one turn because the vacuum representation has integer L₀. In the sector h = 1/16 this fails, but the field concerns the vacuum space only.

## 3. `irreducible`

**Lean.** Every bounded operator that commutes with all A(I), I any arc, is a scalar.

**Argument.** KL p. 6 says that a net is irreducible if ⋁A(I) = B(H), and: "Indeed A is irreducible iff Ω is the unique U-invariant vector". The invariant
vector is unique since ker L₀ = ℂΩ. Direct check: Vir_c(I) contains U(Diff(I)), and the groups Diff(I) generate Diff⁺(S¹) (KL p. 7), which acts irreducibly on H.

**Status: sourced.**

## 4. `haag`

**Lean.** For every arc I: A(I.compl) = A(I)′, as von Neumann algebras.

**Argument.** (S3). LN Theorem 6.2.3 (ii), p. 89: "Haag duality: For every interval I, A(I′) = A(I)′." The same theorem is in Brunetti–Guido–Longo and Gabbiani–Fröhlich (both in `refs/`).

**Status: sourced.** **Traps.** This is duality on the circle: the complement of (a,b) is one arc and contains ∞. Duality on the line, with the algebra
generated by the two half-lines, is stronger. It is equivalent to `additive` at p = ∞, and it fails for c > 1 (negative control 2).

## 5. `inner`

**Lean.** For every arc I, A(I) is the bicommutant of the union of all A(J) with closure(J) ⊆ I.

**Argument.**
1. The union is contained in A(I) by isotony, so only "⊆" needs proof.
2. For I = (−1,1) let g_s, s > 0, be the dilation x ↦ e^{−s}x. Then closure(g_s I) = [−e^{−s}, e^{−s}] ⊂ I, and g_s → 1 as s → 0.
3. For a ∈ A(I) put a_s = U(g_s)aU(g_s)* ∈ A(g_s I). U is strongly continuous and the norms are bounded, so a_s → a strongly.
4. So a lies in the bicommutant. For another arc choose a Möbius map k with kI = (−1,1) and use k⁻¹g_sk. Möbius maps are homeomorphisms of the circle and preserve compact inclusion.

**Status: derived.** Also LN Corollary 6.2.6 (p. 90): "Let I and I_i be intervals with I ⊂ ∪_i I_i. Then A(I) ⊂ ∨_i A(I_i)." The step uses only one-parameter
groups that shrink I, so it also holds for the time-zero net of the full case.

**Traps.** Arcs that contain ∞ or end at ∞ are covered by step 4.

## 6. `additive`

**Lean.** For all arcs I, I₁, I₂ and every point p of ℝ ∪ {∞} with p ∈ I and I ∖ {p} = I₁ ∪ I₂, A(I) is the bicommutant of A(I₁) ∪ A(I₂).

**The geometry is not degenerate.** I ∖ {p} has exactly two connected components, both open. I₁ and I₂ are connected and not empty (`IsConnected` includes that),
and neither can be all of I ∖ {p}. So {I₁, I₂} is the set of the two components. They share the end point p, which may be ∞. This is
the usual strong additivity (Carpi p. 5: "if for every I, I₁, I₂ ∈ I with I₁, I₂ obtained by removing a point from I we have A(I₁) ∨ A(I₂) = A(I)").
By Möbius covariance one case (I, p) implies every other, because PSL(2,ℝ) acts transitively on positively ordered triples. In particular p = ∞ is not special.

### 6a. All c < 1

1. KL Corollary 3.4, p. 15: "The Virasoro net on the circle Vir_c with central charge c < 1 is completely rational." In Longo, p. 19: "A is completely rational if A is split, strongly additive and the index μ_A < ∞."
2. KL Corollary 3.3, p. 15: Vir_c is isomorphic to the coset net of SU(2)_{m−1} ⊂ SU(2)_{m−2} × SU(2)_1.
3. Longo Corollary 28, p. 22: the coset nets of the diagonal inclusions are completely rational. Proof there: "As the conformal net SU(N)_k is completely rational [45] (a correct proof of the strong additivity is contained in [41]), and the subnets in Xu's list are cofinite [43, 44], it is then enough to apply Theorem 24." Here [45] is Xu-d, [41] is TL-thesis, [43] is Xu-c, Corollary 3.1 (PDF p. 34).
4. Longo Theorem 24, p. 20: for a conformal subnet B ⊂ A of finite index, "A is completely rational iff B is completely rational."
5. For SU(2)_k the input is TL-thesis, Proposition 1.3.2 (p. 77–78) and Corollary 1.3.3, "von Neumann density". The proposition says that loops in an interval that are trivial to all orders at finitely many points are strongly dense. This is strong additivity of the loop group net.

**Status: sourced.** Longo's warning, p. 22, footnote 2: "The reader should be warned that several proofs of strong additivity for specific models in the literature
are fallacious." I read the statements in this chain and the proof in item 5. I did not check the proofs of Xu.

### 6b. Second proof for c = 1/2

This is Bö Lemma 4.1 (p. 18–20): "We have Haag duality on the punctured circle", R(I)′ = R_ζ(I′), where R_ζ(I′) is generated by the bounded intervals disjoint from I. The proof in our words:

1. Let ψ be the real Majorana field on the circle in the vacuum (Neveu–Schwarz) representation. ψ(f) is bounded and norm-continuous in f ∈ L²(S¹), and ψ(f)ψ(g) = −ψ(g)ψ(f) if f and g have disjoint supports. Let B(I) be the even part, on the even space H_e: the von Neumann algebra generated by all ψ(f)ψ(g) with f, g ∈ L²(I).
2. **Vir_{1/2} = B.**
   - (i) The field T made from ψ has c = 1/2 (CLTW p. 28; BLM Prop. 6.2, p. 35) and e^{iT(f)} ∈ B(I) for supp f ⊂ I (CLTW p. 28, by twisted duality).
   - (ii) H_e has integer L₀-spectrum, because an even number of modes with half-integer energy is excited. A unitary positive-energy module with c = 1/2 and finite-dimensional levels is a direct sum of lowest-weight modules with h ∈ {0, 1/16, 1/2} (TL (6.1.5)–(6.1.6), p. 16; Bö p. 2). Integer energies force h = 0, and ker L₀ in H_e is ℂΩ. So H_e = L(1/2, 0).
   - (iii) So Ω is cyclic in H_e for both nets. Vir_{1/2}(I) is invariant under the modular group of (B(I), Ω), which is geometric. By Takesaki's theorem there is a conditional expectation of B(I) onto Vir_{1/2}(I) that preserves Ω, and since Ω is cyclic for the smaller algebra and separating for the larger, the two agree. This is the argument of KL Lemma 2.2, p. 9. It does not use strong additivity.
3. Let I ∖ {p} = I₁ ∪ I₂. Write f = f₁ + f₂ and g = g₁ + g₂ with f_i, g_i ∈ L²(I_i). Then ψ(f)ψ(g) is a sum of four terms. ψ(f₁)ψ(g₁) and ψ(f₂)ψ(g₂) lie in M := B(I₁) ∨ B(I₂). It remains to show ψ(f₁)ψ(g₂) ∈ M; the fourth term is, up to a sign, of the same form.
4. Choose h_i ∈ L²(I_i) with λ := ⟨Ω, ψ(h₁)ψ(h₂)Ω⟩ ≠ 0. This is possible since the two-point function is a non-zero multiple of 1/(x−y): in a chart where I is bounded take h₁, h₂ ≥ 0 and not zero.
5. Let D_n be the powers of a hyperbolic Möbius map with attracting fixed point p and repelling fixed point outside the closure of I. Put Z_n = U(D_n)ψ(h₁)ψ(h₂)U(D_n)* = ψ(h₁ⁿ)ψ(h₂ⁿ). The supports of h_iⁿ lie in I_i and shrink to p, and ‖Z_n‖ is bounded.
6. Z_n → λ·1 weakly: let K be an arc whose closure does not contain p, and a, b ∈ B(K). For large n, Z_n commutes with b, so ⟨aΩ, Z_n bΩ⟩ = ⟨b*aΩ, Z_nΩ⟩ = ⟨U(D_n)*b*aΩ, ψ(h₁)ψ(h₂)Ω⟩. U(D_n)* tends weakly to the projection onto ℂΩ, since ℂΩ is the space of invariant vectors of U (Howe–Moore). The limit is λ⟨aΩ, bΩ⟩. Vectors aΩ are dense by Reeh–Schlieder.
7. ψ(f₁)ψ(g₂)Z_n = ψ(f₁)ψ(g₂)ψ(h₁ⁿ)ψ(h₂ⁿ) = −[ψ(f₁)ψ(h₁ⁿ)]·[ψ(g₂)ψ(h₂ⁿ)] ∈ M. The left side tends weakly to λψ(f₁)ψ(g₂). So ψ(f₁)ψ(g₂) ∈ M. ∎

**Status: derived**, with the independent source Bö. Do not use BLM Theorem 6.3 (p. 36) for item 2: its proof uses that "the Virasoro net on the real line is Haag-dual [36]", which is the statement to be proved.

**Traps.** ∞ inside I: covered, all arcs. I₁, I₂ share p but no other point, also when I is the circle without a small arc.

## 7. `implementers`

**Lean.** There is one map U from `circleDiffeoGroup` to unitaries on H with all of the following.
- (D1) U(g)A(I)U(g)* = A(gI) for all g and I.
- (D2) If the closure of {p : gp ≠ p} is contained in the arc I, then U(g) ∈ A(I).
- (D3) For all g, h there is z with |z| = 1 and U(g)U(h) = zU(gh). No cocycle condition is asked beyond that.
- (D0) For every n, every S ⊆ ℝⁿ without any condition on S, every F : ℝⁿ × ℝ → ℝ that is C^∞ at each point of S × ℝ, and every family h : S → `circleDiffeoGroup` such that F(s,·) lifts h(s): the map s ↦ |⟨η, U(h(s))ξ⟩| is continuous on S, for all ξ, η.

`circleDiffeoGroup` consists of the homeomorphisms with a strictly increasing C^∞ lift f with C^∞ inverse and f(t+1) = f(t)+1. This is Diff⁺(S¹).

**Argument.**
1. TL Theorem 6.1.1, p. 16: a unitarisable highest weight representation of Vir "exponentiates uniquely to a projective unitary representation of Diff⁺(S¹) on the Hilbert space completion H of V." By the definition on TL p. 10 an exponentiation is "a strongly continuous homomorphism ρ : G → PU(H)". The topology of Diff⁺(S¹) is the C^∞ topology (Carpi p. 5). Choose any lift U(g) of ρ(g). The choice need not be continuous.
2. (D3) holds because ρ is a homomorphism.
3. (D1): U(g)U(Diff(I))″U(g)* = U(g Diff(I) g⁻¹)″ = U(Diff(gI))″. The phases do not matter for the generated algebra. KL p. 6, axiom G, states the same.
4. (D2): if the closure of the moved points lies in I, then g is the identity on the complement of I, so g ∈ Diff(I) and U(g) ∈ U(Diff(I))″ = A(I). For g = 1 the set is empty, U(1) is a phase, and it lies in every A(I).
5. (D0). S is metrizable, so take s_k → s in S. It is enough to show h(s_k) → h(s) in the C^∞ topology, since |⟨η, Uξ⟩| depends only on the class of U in PU(H) and is continuous there.
   - Let f_s be a lift of h(s) as in the definition. F(s,·) is continuous and covers the same map, so F(s,·) − f_s is continuous with integer values, hence constant. So F(s,·) is smooth with F(s,t+1) = F(s,t)+1.
   - Fix m. F is C^∞ at (s,t) for each t ∈ [0,1]. So there is an open neighbourhood of (s,t) in ℝⁿ × ℝ where ∂_t^m F exists and is continuous. Finitely many of them cover {s} × [0,1], so they contain {s'} × [0,1] for s' near s.
   - By uniform continuity on a compact neighbourhood, sup_{t∈[0,1]} |∂_t^mF(s_k,t) − ∂_t^mF(s,t)| → 0. By periodicity this holds on ℝ. For all m together this is C^∞ convergence.

**Status: sourced, with the continuity derived.**

**Traps.** F is smooth only at the points of S × ℝ, but `ContDiffAt` gives a full neighbourhood in ℝⁿ × ℝ, also when S has no interior.
In Mathlib `ContDiffAt ℝ ∞` is C^m near the point for each finite m, with a neighbourhood that may depend on m; the argument fixes m first.
Carpi p. 5 says that Diff(I) are the diffeomorphisms "which act as the identity on I". This does not fit his own (28), (30) and (12); the definition of KL p. 7 (identity on I′) is the consistent one and is used here.

## 8. `split`

**Lean.** For any two arcs with disjoint closures there is a unitary W : H → H ⊗ H (Hilbert tensor product) with W(ab)W* = a ⊗ b for all a ∈ A(I₁), b ∈ A(I₂). W may depend on the pair.

**Argument.**
1. Split property: DLR Theorem 3.2, p. 11: "If A satisfies the trace class condition, then A is split." The condition is Tr e^{−βL₀} < ∞ for all β > 0 (DLR p. 2), which is field 1. Carpi p. 5 quotes it in this form. A second source with no trace condition is MTW Theorem 5.4, p. 21: "A conformal net (A, U, Ω) on the circle automatically has the split property."
2. The closures of I₁ and I₂ are disjoint, so closure(I₁) ⊂ I₂′. So there is a type I factor F with A(I₁) ⊂ F ⊂ A(I₂′) = A(I₂)′. By the truth `split-tensor-product`, ab ↦ a ⊗ b extends to a normal isomorphism Φ : A(I₁) ∨ A(I₂) → A(I₁) ⊗̄ A(I₂).
3. Ω is cyclic for A(I₁) ∨ A(I₂) by (S1). It is also separating: the circle without the two closed arcs contains an arc K, A(K) commutes with both algebras, and Ω is cyclic for A(K).
4. Ω ⊗ Ω is cyclic and separating for A(I₁) ⊗̄ A(I₂). By the truth `haagerup-standard-form-spatiality`, Φ is implemented by a unitary W : H → H ⊗ H.

**Status: sourced, with the unitary derived.**

**Traps.** Arcs with a common end point are excluded by the hypothesis; for them the statement would be false. Two disjoint closed arcs always leave two open gaps, however small, so step 3 holds when the union is almost the circle.

## 9. `tomita`

**Lean.** With J the arc of turns (−1/128, 1/128) and M = A(J.compl): (M ⊗̄ M)′ = M′ ⊗̄ M′ on H ⊗ H.

**Status: sourced.** It is the truth `tomita-commutation-tensor`, for all von Neumann algebras. It restricts no net.

## 10. `spatial`

**Lean.** For every arc I and every function π : B(H) → B(H) that satisfies the following, there is a unitary V with π(a) = VaV* for all a ∈ A(I).
Conditions: π(1) = 1; on A(I) π is linear, multiplicative and *-preserving; for every real r, π is continuous on {a ∈ A(I) : ‖a‖ ≤ r} from the strong to the
strong operator topology. The space of π is H itself. Nothing is asked of π off A(I).

**Argument.** Let M = A(I), a type III factor on the separable space H (S4).
1. *The condition implies normality.* Let a_i ↑ a be a bounded increasing net of positive elements of M. Then a_i → a strongly and all a_i lie in one ball. So π(a_i) → π(a) strongly, and π(a) is the supremum of the increasing net π(a_i). So π|M is normal.
2. *Normality implies the condition* (needed for `rigid`). Let a_i → a strongly with ‖a_i‖, ‖a‖ ≤ r in M. Then (a_i−a)*(a_i−a) → 0 weakly and is bounded, so it tends to 0 σ-weakly. A normal *-homomorphism is σ-weakly continuous, so ‖π(a_i−a)ξ‖² = ⟨ξ, π((a_i−a)*(a_i−a))ξ⟩ → 0.
3. By the truth `type-iii-normal-representation-equivalence` with K = H ≠ 0 there is a unitary V with π(a) = VaV* on M.

**Status: derived.** **Traps.** The representation space is H, so its separability is automatic. No universe question arises. The field fails for type I factors on an infinite-dimensional space (π could change the multiplicity), so it does need type III.

## 11. `rigid`

**Lean.** Let π : B(H) → B(H) be any function with (a) and (b).
- (a) π(1) = 1, and on A(J) for each bounded arc J, π is linear, multiplicative, *-preserving, and strongly continuous on norm balls.
- (b) For every bounded arc I there is a unitary V with π(a) = VaV* for all a ∈ A(J) and all bounded arcs J disjoint from I. One V serves all these J.

Then there are ρ : B(H) → B(H), a bounded arc I₀ and S ∈ B(H) with S*S = 1 such that
- (c) ρ is localised in I₀: it satisfies (a), ρ(a) = a on A(J) for bounded J disjoint from I₀, and ρ(A(J)) ⊆ A(J) for bounded J ⊇ I₀;
- (d) ρ is transportable: for each bounded arc L there are ρ′ localised in L and a unitary u with uρ(a) = ρ′(a)u on all A(J), J bounded;
- (e) π(a)S = Sρ(a) for all a ∈ A(J), J bounded;
- (f) for every bounded arc C there are η, localised in C and transportable, and R with R*R = 1 and ρ(η(a))R = Ra on all A(J), J bounded.

π may be reducible, with infinite multiplicity. S need not be onto. ρ is not required to be irreducible.

**Dictionary to KLM.** Let 𝔄 be the norm closure of the union of A(J), J bounded. That union is directed, so π is a well-defined *-homomorphism on it, contractive,
and extends to 𝔄. Off the union the values of all our functions are irrelevant: set them to 0. Condition (b) is the DHR criterion of KLM Appendix B, p. 37. There
too the arcs J may touch I at an end point. By field 10, steps 1 and 2, "locally normal" has the same meaning.

**Step 1. The criterion gives localised endomorphisms.** Let L be a bounded arc, V_L as in (b), and ρ_L(a) := V_L*π(a)V_L.
- ρ_L satisfies (a), and ρ_L(a) = a on A(J) for J disjoint from L.
- Let J ⊇ L be bounded and a ∈ A(J). For bounded K disjoint from J and b ∈ A(K), choose a bounded arc containing J and K. There ρ_L(a) commutes with ρ_L(b) = b. J.compl without ∞ is the union of two half-lines. By `additive` at ∞ and `inner` for each half-line, A(J.compl) is generated by the A(K) with K bounded and disjoint from J. So ρ_L(a) ∈ A(J.compl)′ = A(J) by `haag`.
- For two arcs L, L′ the unitary u = V_{L′}*V_L intertwines ρ_L and ρ_{L′}.

So every representation with (a) and (b) is equivalent to a localised transportable endomorphism. The same step applies to any representation with (a) and (b) on
another space of the same dimension. In particular (c) and (d) hold for every ρ found below.

**Step 2. Conjugates in every arc.** Suppose ρ and σ are localised and transportable and R ∈ B(H) satisfies R*R = 1 and ρ(σ(a))R = Ra. Let C be bounded. Choose η localised in C and a
unitary u with uσ(a) = η(a)u. By `haag`, u ∈ A(K) for a bounded arc K that contains both localisation arcs (truth `klm-dhr-charge-transportability`). Put R_C := ρ(u)R. Then
R_C*R_C = 1 and ρ(η(a))R_C = ρ(uσ(a)u*)ρ(u)R = ρ(u)ρ(σ(a))R = R_C a. So (f) needs only one conjugate, in one arc.

**What remains (★):** every π with (a), (b) contains some irreducible ρ that has a conjugate R. There are two routes.

### Route A: complete rationality (all c < 1)

Uses: `additive`, `haag`, split, μ < ∞, modular PCT, H separable, A(I) type III.

*Complete rationality in the sense of KLM Definition 8, p. 10.* Split and strong additivity are fields 8 and 6. Finite μ-index: KL Corollary 3.4, p. 15, and KL p. 17, where μ = m(m+1)/(8 sin²(π/m) sin²(π/(m+1))) is quoted from Xu. For m = 3 this is
12/(8·(3/4)·(1/2)) = 4, the value for the Ising net, 1 + 1 + (√2)². Modular PCT, KLM p. 11 (4): the modular conjugation of A(a,∞) maps A(I) to A(2a − I). By (S2) it is U(r_I) for I = (a,∞), and the reflection that fixes a and ∞ is x ↦ 2a − x.

KLM Corollary 39, p. 27: "Let A be completely rational with modular PCT. Every sector of A is a direct sum of finite dimensional sectors." This is the blessed truth
`klm-sector-decomposition`, and `klm-pct-sector-conjugates` gives R. With steps 1 and 2 this is `rigid`.

The printed proof of Corollary 39 starts with "Assuming the contrary, by Proposition 59 we have an irreducible sector [ρ] with infinite dimension." This uses that a reducible sector is a direct sum of irreducible ones, which is Corollary 14 (p. 14)
and Appendix C. The main computation works for reducible ρ without that reduction:

1. Let ρ be localised in a bounded arc I₁ ⊂ (0,∞) with closure in (0,∞), equivalent to π, and ρ′ equivalent to ρ and localised in I₂ = −I₁ (step 1). Let u be the unitary with uρ(a) = ρ′(a)u, and E = I₁ ∪ I₂. For bounded K disjoint from E, u commutes with A(K), so u ∈ A(E′)′ = Â(E).
2. Let ρ_i be the finitely many irreducible sectors with finite dimension, localised in I₁, and ρ̄_i their conjugates localised in I₂. By KLM Theorem 33 (p. 24) and Proposition 36 (p. 25), and as in the proof of Corollary 39, u = Σ x_iR_i, a finite sum with unique x_i ∈ A(E), where R_iz = ρ_iρ̄_i(z)R_i for all local z.
3. Let x ∈ A(I₁). Then ρ′(x) = x, so xu = uρ(x). Since ρ̄_i acts trivially on A(I₁), R_iρ(x) = ρ_i(ρ(x))R_i. By uniqueness xx_i = x_iρ_i(ρ(x)) for each i.
4. u ≠ 0, so some x_i ≠ 0. A(E) ≅ A(I₁) ⊗̄ A(I₂) by `split`. Apply id ⊗ φ with a normal functional φ of A(I₂) such that y := (id ⊗ φ)(x_i) ≠ 0. Then y ∈ A(I₁) and xy = yρ_i(ρ(x)).
5. Put T = y* and σ = ρ_i. Taking adjoints, Tx = σ(ρ(x))T for x ∈ A(I₁). For bounded K disjoint from I₁ and x ∈ A(K): σ(ρ(x)) = x and T commutes with x. A bounded J ⊇ I₁ is I₁ and at most two end points of I₁ and at most two further arcs. By `additive` and local normality, Tx = σ(ρ(x))T on A(J). So T ≠ 0 intertwines id and σρ.
6. Let σ̄ be a conjugate of σ, with R ∈ (id, σ̄σ) and R̄ ∈ (id, σσ̄) multiples of isometries such that R̄*σ(R) = 1 (KLM p. 13, "standard solution for the conjugate equation"). Put X = R*σ̄(T). Since σ̄(T) ∈ (σ̄, σ̄σρ) and R* ∈ (σ̄σ, id), X ∈ (σ̄, ρ).
7. X ≠ 0: σ(X)R̄ = σ(R*)σσ̄(T)R̄ = σ(R*)R̄T = (R̄*σ(R))*T = T ≠ 0.
8. X*X commutes with σ̄(𝔄), and σ̄ is irreducible, so X*X is a positive scalar. S₀ = X/‖X‖ is an isometry with ρ(a)S₀ = S₀σ̄(a). With π = V_{I₁}ρ(·)V_{I₁}* the isometry S := V_{I₁}S₀ satisfies (e) for the endomorphism σ̄. It has the conjugate σ and the isometry ‖R‖⁻¹R. This is (★). ∎

What route A still takes from KLM: Theorem 33 and Proposition 36. Theorem 33 uses Lemma 31, p. 23, which uses Lemma 27 and Corollary 28 (p. 22) and through them Corollary 14, Corollary 59 and
Proposition 56. So the argument above removes the reducible case from Corollary 39 itself, but Appendix C is still used further down.

*Second source for the statement.* BDH Theorem 3.14, PDF p. 30: "Let A be a conformal net with finite index. Then all A-sectors are (possibly infinite) direct sums of irreducible
sectors, and all irreducible A-sectors are finite. Moreover, there are only finitely many isomorphism classes of irreducible sectors." Comparison of hypotheses:

| | KLM Cor. 39 | BDH Thm 3.14 |
|---|---|---|
| net | on ℝ, Haag dual, split, strongly additive, μ < ∞, modular PCT | irreducible, coordinate-free on all intervals, diffeomorphism covariant, split and strongly additive by axiom, finite index |
| representations | DHR on the line; "separable" from Appendix C | sectors of the circle; separable preduals (BDH p. 30) |
| proof | two-interval inclusion | sector of an annulus; the title of the theorem refers to KLM Lemma 13, Cor. 14 and 39 |

It is a second proof that irreducible sectors are finite. For the decomposition it refers to KLM, so it is **not independent** there.

### Route B: classification (c = 1/2 in full, c < 1 with KL)

Uses: `additive`, `haag`, split, H separable. It does not use μ < ∞, PCT or KLM Theorem 33.

1. π is a DHR representation of the line net. By the truth `klm-dhr-line-restriction` (KLM Proposition 50, p. 38) it extends to a locally normal representation of the circle net. This uses strong additivity.
2. KLM Proposition 56, p. 41: restricted to a separable C*-algebra that is σ-weakly dense in the local algebras, π = ∫^⊕ π_λ dμ(λ) with irreducible π_λ, and π_λ "extends to a locally normal representation … for almost all λ". This uses the split property.
3. Weiner-P Corollary 3.9, p. 19: "An irreducible representation of the local net A_{Vir,c} must be one of those that we get by integrating a positive energy unitary representation of the Virasoro algebra corresponding to the same central charge." Positivity of the energy is proved there (Theorem 3.8, p. 18), not assumed. So π_λ ≅ π_h with h allowed for c. For c < 1 there are finitely many h, given by TL (6.1.6), p. 16. For c = 1/2: h ∈ {0, 1/16, 1/2}.
4. KLM Lemma 60, p. 42: for irreducible σ "the set X_σ ≡ {λ, π_λ ≃ σ} is measurable." So X is, up to a null set, a finite disjoint union of measurable sets X_h, and π ≅ ⊕_h π_h ⊗ 1. At least one X_h is not a null set, so π contains some π_h. The same argument is in Carpi, proof of Proposition 2.2, p. 13.
5. *Conjugates for c = 1/2.* Bö constructs localised transportable endomorphisms ρ₀ = id, ρ₁, ρ_{1/2} of the net of 6b (p. 21–23) that belong to three inequivalent irreducible representations. By item 3 there are at most three classes, so these are all; one need not match the labels. Bö Theorem 4.4, p. 24: "[ρ²_{1/2}] = [ρ₀] + [ρ₁] … [ρ₁²] = [ρ₀]". So for each of them there is an isometry R with ρ(ρ(a))R = Ra, and ρ is its own conjugate. With step 2 this is (★). No dimension theory is used. ∎
6. *Conjugates for c < 1.* KL p. 17: "All the irreducible DHR sectors of the Virasoro net on the circle with central charge c = 1 − 6/m(m + 1) are given as [λ_(p,q)]", with fusion rules that make their indices finite. Finite index gives R by `klm-pct-sector-conjugates`.

**Status: derived**, from sourced statements, by two routes. The routes share step 1, step 2 and KLM Proposition 56.

**The weakest step.** KLM Proposition 56 and Propositions 55 and Lemma 54 behind it (p. 40–41). I read the proofs. The idea is to use compact operators in the intermediate type I factors: a representation is locally normal
exactly if its restrictions to countably many such algebras of compact operators are non-degenerate, and this passes to almost every λ. I found no gap. I have no second written proof. KLM p. 39 name a
predecessor for locally normal states under the split property, Takesaki and Winnink. Not read.
For c < 1 it might be avoided: the L₀-spectrum of a positive-energy representation should be discrete, because the Kac determinants allow only finitely many lowest weights. I have not worked this out.

**Traps.**
- Properly infinite algebras and separable spaces are required in KLM Appendix B, p. 36. Both hold.
- In (b), V depends on I only. For given I the arcs J lie on both sides of I. That is the algebra of the complement, as in KLM.
- (f) asks for ρ(η(a))R = Ra, with ρ outside. In route A, ρ is σ̄ and η is σ, so R ∈ (id, σ̄σ), which is the correct order.
- An infinite-dimensional summand cannot appear, since π contains one of finitely many classes, all with conjugates.
- KL Corollary 3.4 is used for μ < ∞ in route A only.
- LX Theorem 4.9 and 5.3 (p. 20, 24) give a further check for c = 1/2: a split net whose irreducible sectors are all finite-dimensional is completely rational or has uncountably many irreducible sectors. Items 3 and 5 give three sectors, so μ < ∞ follows without KL.

## 12. The chiral hypothesis

**Lean.** A is a `LocalMobiusNet`; the field structure holds with Rot(x) = A.U(mobiusRot(2πx)); and A.U(mobiusRot t) = stripUnitary X t for all real t.

**Argument.** The conditions of `LocalMobiusNet` are KL p. 5–6, A to E. The library's positivity says that U(rot θ) has no non-zero vector with character e^{inθ}, n < 0; this is L₀ ≥ 0. By definition stripUnitary X t is an operator U with U∘X = f_t(X), f_t(z) = z·e^{−it log|z|}, if there is one. For injective self-adjoint X
the range of X is dense, so U is unique. For X = e^{−L₀} the operator e^{itL₀} solves the equation, since −log X = L₀. And U(mobiusRot t) = e^{itL₀}.

**Status: derived.** **Trap.** With the other sense of rotation this equation would fail, while all fields of section 1 to 11 would still hold. So this hypothesis carries the sign of the energy.

## 13. The full case

**Lean.** A is a `CylinderNet` H; A.timeZeroNet satisfies the structure with some Rot and X; `IsMobiusCovariant`: for every pair (φ_R, φ_L) of lifted Möbius maps there is a unitary that carries A(O) onto A(O′) whenever the double cone O′ is the image of O; `IsTimeCovariant`: stripUnitary X s does this for (a_R, a_L) ↦ (a_R + s, a_L + s), for every real s.
Coordinates: a_R = t − x, a_L = t + x. The deck group acts by (a_R − 2πk, a_L + 2πk). The time-zero cone of the arc (α,β) is the lift of (−β,−α) × (α,β).

**The net.** Let B = Vir_c, c < 1, on H₀. Let L(O) be the arc of all e^{ia_L} and Q(O) the arc of all e^{ia_R}, for (a_R,a_L) ∈ O. Both are proper arcs, since the sides of O are shorter than 2π, and both are invariant under deck transformations. Put H = H₀ ⊗ H₀, vacuum Ω ⊗ Ω, and

> A(O) = B(L(O)) ⊗̄ B(Q(O)).

1. *Isotony* is clear. *Locality:* let O₁ be in the causal complement of O₂, so (b_R − a_R)(b_L − a_L) < 0 for all b ∈ O₁ and a ∈ O₂. If L(O₁) and L(O₂) met, a deck transformation of a would give b_L = a_L and the product 0. The same holds for Q. So both pairs of arcs are disjoint and the algebras commute.
2. *Möbius pairs.* If φ_L lifts g_L and φ_R lifts g_R, then U(g_L) ⊗ U(g_R) carries A(O) onto A(O′).
3. *Time.* (a_R + s, a_L + s) rotates both arcs by +s. It is implemented by e^{isL₀} ⊗ e^{isL₀} = e^{isD} with D = L₀ ⊗ 1 + 1 ⊗ L₀. So X = e^{−D} = e^{−L₀} ⊗ e^{−L₀} and stripUnitary X s = e^{isD}. The energy is positive in both factors, and D(Ω⊗Ω) = 0 without a Casimir shift.
4. *Time-zero net.* For I = (α,β): L = I and Q = rI, where r is the reflection θ ↦ −θ, in the chart x ↦ −x. So T(I) := A.timeZeroNet(I) = B(I) ⊗̄ B(rI). Let B^r(I) = B(rI). It is a net on the circle with isotony, locality and (S1)–(S4), with the representation U^r(g) = U(rgr), whose rotations have negative generator. T = B ⊗̄ B^r.
5. *Rotations.* Rotation by x turns is (a_R − 2πx, a_L + 2πx). Rot(x) = e^{2πixL₀} ⊗ e^{−2πixL₀}. Rot(1) = 1 since L₀ has integer spectrum. Rot commutes with X and fixes the vacuum. Its generator L₀ ⊗ 1 − 1 ⊗ L₀ has no sign; the field `rotation` asks for none.

**Fields for T.**
- `dynamics`: Tr X^t = (Tr e^{−tL₀})² < ∞ for t > 0. ker(X − 1) = ker D = ker L₀ ⊗ ker L₀ = ℂ Ω⊗Ω.
- `haag`: T(I)′ = B(I)′ ⊗̄ B(rI)′ = B(I′) ⊗̄ B(rI′) = T(I′), by `tomita-commutation-tensor` and r(I′) = (rI)′.
- `irreducible`: the commutant of all B(I) ⊗̄ B(rI) contains only elements that commute with ⋁B(I) ⊗ 1 and 1 ⊗ ⋁B(rI), so only scalars.
- `inner`: the argument of section 5 for T, with U(g) ⊗ U(rgr) for the Möbius maps g_s.
- `additive`: if I ∖ {p} = I₁ ∪ I₂, then rI ∖ {rp} = rI₁ ∪ rI₂. T(I₁) ∨ T(I₂) contains (B(I₁) ∨ B(I₂)) ⊗ 1 = B(I) ⊗ 1 and also 1 ⊗ B(rI).
- `implementers`: U_T(g) = U(g) ⊗ U(rgr). rgr preserves the orientation and has the lift t ↦ −f(−t). (D1)–(D3) hold in each factor; the moved points of rgr are the image under r of those of g. For (D0): F smooth at S × ℝ implies −F(s,−t) smooth there, both classes are continuous in PU(H₀) by section 7, and (u,v) ↦ u ⊗ v is continuous from PU(H₀) × PU(H₀) to PU(H).
- `split`: if W₁ and W₂ belong to (I₁, I₂) for B and to (rI₁, rI₂) for B, then W₁ ⊗ W₂ followed by the exchange of the second and third tensor factor belongs to (I₁, I₂) for T.
- `tomita`: holds for all algebras.
- `spatial`: B(I) ⊗̄ B(rI) is a type III factor on a separable space (a tensor product of factors, one of them type III). Section 10 applies.
- `rigid`: route A applies to T. KLM Definition 8 asks for no positive energy.
  - Split and strong additivity are shown above.
  - μ_T = μ_B². For E = I₁ ∪ I₂ the inclusion T(E) ⊂ T̂(E) is the tensor product of the inclusions for B and for B^r, by `tomita-commutation-tensor`, and the minimal index is multiplicative. BDH, PDF p. 26: "μ(A ⊗ B) = μ(A)·μ(B)".
  - Modular PCT: the modular conjugation of T(a,∞) = B(a,∞) ⊗̄ B(−∞,−a) for Ω⊗Ω is J₁ ⊗ J₂, where J₁ reflects at a and J₂ at −a. It maps B(I) ⊗̄ B(rI) onto B(2a − I) ⊗̄ B(−2a − rI), and −2a − rI = r(2a − I). So it maps T(I) onto T(2a − I).

  KLM use the same net themselves, in the proof of Lemma 31, p. 23: "We define a net Ã on R setting Ã(I) ≡ A(I) ⊗ A(I)^opp = A(I) ⊗ A(−I)".

**Sources that agree.** KL2 p. 10, on the time-zero net C of a two-dimensional net: "Note that C is local but not conformal (positivity of energy does not hold). However C inherits all properties from a) to e) from A." Longo p. 27: "if A is a finite-index local extension of
a 1 + 1-dimensional chiral net A₁ ⊗ A₂, … then A_{t=0} is split and strongly additive iff both A₁ and A₂ are split and strongly additive." The second statement suggests that also non-product full nets satisfy the fields. I did not work that out.

**Status: derived.** **Traps.** The period is one turn (item 5). The two factors rotate in opposite senses under Rot and in the same sense under time (items 3, 5). No Casimir shift (item 3).

## 14. All fields on one space

One H, one Ω, one net: the completion of L(c,0), its lowest-weight vector, and Vir_c. X, Rot and U are functions of the same representation of Diff⁺(S¹).
The fields ask for no relation between the U of `implementers` and Rot, or between W and Ω. So the separately proved fields hold together.
Pairs that could have been in conflict: `irreducible` with `tomita` (no); `rigid` with `spatial` (no; `spatial` is about one arc, `rigid` about all bounded arcs); `split` for all disjoint closures with `additive` for touching arcs (no; the
existence of W for arcs with a common end point would contradict it, and it is not asked).

## 15. Negative controls

| Net | Field that fails | Why | Status |
|---|---|---|---|
| U(1)-current net | `rigid` | continuous direct integral of charges, no summand has a conjugate | derived below, with Bischoff p. 9 |
| Vir_c, c > 1 | `additive`, at p = ∞ | Haag duality on the line fails | sourced: BSM p. 17–20 |

**U(1)-current net.** It is strongly additive (BSM p. 20 for the duality on ℝ; Carpi p. 25: "A_U(1) is strongly additive (see [5, 26])") and has trace-class heat, Tr e^{−tL₀} = ∏(1−e^{−tk})^{−1}, so it is split. Bischoff p. 9:
"the sectors depend only on this charge q", and "because there are infinitely many sectors (with dimension 1) the index of the inclusion (1) is infinite and the nets cannot be completely rational."
Infinitely many irreducible sectors alone do not contradict `rigid`, since each α_q has the conjugate α_{−q}. The failure comes from reducible representations:

1. Let ℓ be smooth and real with bounded support in I₀ and ∫ℓ = 1. Let α_q(W(f)) = e^{iq∫fℓ}W(f) (Bischoff p. 9). On H ⊗ L²([0,1]) ≅ H put π = ∫^⊕ α_q dq.
2. π satisfies (a) and (b). On a bounded J, α_q is implemented by a Weyl unitary W(qL_J), strongly continuous in q, so π|A(J) is unitarily equivalent to a ⊗ 1 and normal. For (b), move ℓ into I by such unitaries. On A(I′) one obtains a ⊗ 1, which is equivalent to a because A(I′) is a type III factor.
3. Choose even test functions f_n with bounded support, f_n = 1 on (−n,n), and one-particle norm → 0 (a smoothed logarithmic cutoff). Then W(f_n) → 1 strongly, W(f_n) commutes with A(J) for large n, and π(W(f_n)) → 1 ⊗ M strongly, with M the multiplication by e^{iq}.
4. Suppose ρ, S, η, R are as in `rigid`, η localised in C. From π(a)S = Sρ(a), ρ(W(f_n)) → u := S*(1⊗M)S strongly, S intertwines u and 1 ⊗ M, and u is a unitary in ρ(𝔄)′. The spectral measure of u has no atoms, because that of M has none.
5. η(W(f_n)) = YW(f_n) for large n with one unitary Y ∈ A(C). Put Y_n = η(W(f_n))W(f_n)*.
   - Y_n ∈ A(C): let a ∈ A(J), J bounded and disjoint from C. Then W(f_n)*aW(f_n) ∈ A(J), where η is the identity, so Y_n commutes with a. By `additive`, `inner` and `haag` as in section 11, step 1, Y_n ∈ A(C).
   - Y_n = Y_m for large n, m: g = f_n − f_m vanishes near C, so η(W(g)) = W(g) and W(g) commutes with Y_m. The f_n are even, so W(f_n) = W(g)W(f_m) without a phase. So Y_n = W(g)Y_mW(g)* = Y_m.
6. Put a = W(f_n) in ρ(η(a))R = Ra and let n → ∞: ρ(Y)uR = R.
7. Let F be a type I factor between A(C) and A(C̃), with C̃ bounded and closure(C) ⊂ C̃. Then ρ(F) is a type I factor, ρ(Y) ∈ ρ(F) and u ∈ ρ(F)′. So on H ≅ K₁ ⊗ K₂ they are Y₁ ⊗ 1 and 1 ⊗ u₂. The joint spectral measure of (ρ(Y), u) is equivalent to a product measure whose second factor has no atoms. The set {yv = 1} has measure zero. By 6 the range of R lies in the corresponding spectral subspace, which is 0. So R = 0, a contradiction. ∎

I did not check the other fields of the U(1)-current net one by one.

**Vir_c, c > 1.** BSM realise T with c = 1 + 12x² on the current algebra and compare 𝔄_x(I) with 𝔄_x(I′)′, where 𝔄_x(I′) is generated by the two half-lines, (4.11). BSM p. 18: "It will turn out that this inclusion is proper if x ≠ 0, i.e. Haag duality fails."
On the circle A(I) = A(I′)′ holds (section 4). So the algebra of the two half-lines is smaller than A(I′), which is the negation of `additive` with p = ∞. Further statements: Carpi p. 11: "For c ≤ 1 the Virasoro nets are strongly additive [33, 55] while for c > 1 they are not [5]"; LX p. 3: "if c > 1 then
Vir_c is not even strongly additive [11] and has uncountably many sectors". Whether `rigid` in our form fails for c > 1 is **open** here; I did not look for a proof.

## 16. What is not checked

- No Lean. The derivations in sections 5, 6b, 7, 8, 10, 11, 13 and 15 have had no second reader.
- The proofs in Xu-d and Xu-c. They matter for `additive` and μ < ∞ when 1/2 < c < 1, not for c = 1/2.
- The proof of KLM Lemma 31 beyond a reading. It matters for route A only.
- Theorems used without a new citation: Howe–Moore (section 6b, item 6) and Takesaki's theorem on conditional expectations (6b, item 2). Both are standard, but neither is in `db/truths/`.

## Proposed truths

All with status "candidate". Nobody has checked them against the source except the author of this report.
The quotes are from the text layer of the PDFs, with formulas transcribed.

```toml
[[truth]]
id = "virasoro-net-completely-rational"
statement = '''
Let $c=1-6/(m(m+1))$ with an integer $m\ge 2$. The Virasoro net $\mathrm{Vir}_c(I)=U(\mathrm{Diff}(I))''$ on the vacuum module with central charge $c$ is completely rational: it is split, strongly additive (removing a point from an interval of the circle does not change the generated algebra) and has finite $\mu$-index.
'''
source = "Yasuyuki Kawahigashi and Roberto Longo, Classification of local conformal nets. Case c < 1, arXiv:math-ph/0201015v3."
locator = "Corollary 3.4, p. 15, with Corollary 3.3, p. 15. Definition of the net in §2.2, p. 9. Definition of complete rationality in Longo, arXiv:math/0102196v2, p. 19."
quote = "The Virasoro net on the circle Vir_c with central charge c < 1 is completely rational."
local = "refs/virasoro/kawahigashi-longo-0201015.pdf"
status = "candidate"
lean = "hypothesis"
notes = "m = 2 is the trivial net. The proof cites Longo, Corollary 28, which rests on Xu and on the thesis of Toledano-Laredo."

[[truth]]
id = "finite-index-subnet-complete-rationality"
statement = '''
Let $A$ be an irreducible local conformal net on $S^1$ and $B\subset A$ a conformal subnet of finite index. Then $A$ is completely rational if and only if $B$ is.
'''
source = "Roberto Longo, Conformal subnets and intermediate subfactors, arXiv:math/0102196v2."
locator = "Theorem 24, p. 20, proof in §3.5.2, pp. 22–25. Coset nets in Corollary 28, p. 22. Fermi version for split and strong additivity in Proposition 36, p. 26."
quote = "Let A be an irreducible local conformal net on S¹ and B ⊂ A a conformal subnet with [A : B] < ∞. Then A is completely rational iff B is completely rational."
local = "refs/virasoro/longo-subnets-0102196.pdf"
status = "candidate"
lean = "hypothesis"

[[truth]]
id = "ising-net-duality-punctured-circle"
statement = '''
Let $R(I)$ be the von Neumann algebra generated by the even part of the algebra of the Majorana field over $L^2(I)$ in the Neveu–Schwarz vacuum representation, restricted to the even subspace. Fix $\zeta\in S^1$. For every interval $I$ whose closure does not contain $\zeta$, $R(I)'$ is generated by the algebras $R(I_0)$ of the intervals $I_0$ disjoint from $I$ whose closure does not contain $\zeta$.
'''
source = "Jens Böckenhauer, Localized endomorphisms of the chiral Ising model, arXiv:hep-th/9407079v2."
locator = "Lemma 4.1, p. 18, proof on pp. 18–20."
quote = "We have Haag duality on the punctured circle. For I ∈ J_ζ the following relation holds, R(I)′ = R_ζ(I′)."
local = "refs/virasoro/bockenhauer-9407079.pdf"
status = "candidate"
lean = "hypothesis"
notes = "With Haag duality on the circle this is strong additivity of the net. The identification of this net with Vir_{1/2} is not in the lemma."

[[truth]]
id = "ising-net-fusion-rules"
statement = '''
The chiral Ising net on the punctured circle has localized transportable endomorphisms $\rho_0=\mathrm{id},\rho_{1/2},\rho_1$ of its quasilocal algebra, belonging to three inequivalent irreducible representations, with $[\rho_{1/2}^2]=[\rho_0]+[\rho_1]$, $[\rho_{1/2}\rho_1]=[\rho_1\rho_{1/2}]=[\rho_{1/2}]$ and $[\rho_1^2]=[\rho_0]$.
'''
source = "Jens Böckenhauer, Localized endomorphisms of the chiral Ising model, arXiv:hep-th/9407079v2."
locator = "Theorem 4.4, p. 24. Extension to local von Neumann algebras and transportability, p. 23."
quote = "[ρ²_{1/2}] = [ρ₀] + [ρ₁], [ρ_{1/2}ρ₁] = [ρ₁ρ_{1/2}] = [ρ_{1/2}], [ρ₁²] = [ρ₀], i.e. the localized endomorphisms obey the Ising fusion rules."
local = "refs/virasoro/bockenhauer-9407079.pdf"
status = "candidate"
lean = "hypothesis"

[[truth]]
id = "virasoro-diffeomorphism-exponentiation"
statement = '''
Every unitarisable highest weight representation of the Virasoro algebra exponentiates uniquely to a strongly continuous homomorphism from $\mathrm{Diff}^+(S^1)$ to the projective unitary group of the Hilbert space completion.
'''
source = "Valerio Toledano Laredo, Integrating unitary representations of infinite-dimensional Lie groups, arXiv:math/0106195v1."
locator = "Theorem 6.1.1, p. 16. Definition of exponentiation in §5.1, (5.1.2), p. 10."
quote = "Then, π exponentiates uniquely to a projective unitary representation of Diff⁺(S¹) on the Hilbert space completion H of V."
local = "refs/virasoro/toledano-laredo-0106195.pdf"
status = "candidate"
lean = "hypothesis"
notes = "Proved earlier by Goodman and Wallach, as stated there."

[[truth]]
id = "virasoro-net-irreducible-representations"
statement = '''
Every irreducible locally normal representation of the Virasoro net with central charge $c$ on the circle is obtained by integrating an irreducible unitary positive-energy representation of the Virasoro algebra with the same central charge. Positivity of the energy is a conclusion and not a hypothesis.
'''
source = "Mihály Weiner, Conformal covariance and positivity of energy in charged sectors, arXiv:math-ph/0507066v1."
locator = "Corollary 3.9, p. 19, from Theorem 3.8, p. 18, and Carpi, arXiv:math/0306425v1, Proposition 2.1, p. 12."
quote = "An irreducible representation of the local net A_{Vir,c} must be one of those that we get by integrating a positive energy unitary representation of the Virasoro algebra corresponding to the same central charge."
local = "refs/sectors/weiner-positivity-0507066.pdf"
status = "candidate"
lean = "hypothesis"

[[truth]]
id = "klm-locally-normal-disintegration"
statement = '''
Let $A$ be a split net on the circle as in Appendix C of the source and $\pi$ a locally normal representation of $C^*(A)$ on a separable Hilbert space. In a direct integral decomposition of $\pi$, restricted to the separable $C^*$-algebra $\mathfrak A$ of that appendix, into irreducible representations $\pi_\lambda$, almost every $\pi_\lambda$ extends to a locally normal representation of $C^*(A)$. For an irreducible representation $\sigma$ the set of all $\lambda$ with $\pi_\lambda\simeq\sigma$ is measurable.
'''
source = "Yasuyuki Kawahigashi, Roberto Longo and Michael Müger, Multi-interval subfactors and modularity of representations in conformal field theory, arXiv:math/9903104v2."
locator = "Proposition 56, p. 41, and Lemma 60, p. 42."
quote = "then π_λ extends to a locally normal representation π̃_λ of C*(A) for almost all λ."
local = "refs/klm/math9903104v2.pdf"
status = "candidate"
lean = "hypothesis"
notes = "Used by both routes to rigidity in the audit of 2026-12-22."

[[truth]]
id = "trace-class-implies-split"
statement = '''
A local conformal net on the circle with $\operatorname{Tr}e^{-\beta L_0}<\infty$ for every $\beta>0$ has the split property: whenever the closure of $I_1$ lies in $I_2$ there is a type I factor between $A(I_1)$ and $A(I_2)$.
'''
source = "Claudio D'Antoni, Roberto Longo and Florin Rădulescu, Conformal nets, maximal temperature and models from free probability, arXiv:math/9810003v1."
locator = "Theorem 3.2, p. 11. The trace class condition is on p. 2."
quote = "If A satisfies the trace class condition, then A is split."
local = "refs/covariance/dantoni-longo-radulescu-9810003.pdf"
status = "candidate"
lean = "hypothesis"

[[truth]]
id = "conformal-net-automatic-split"
statement = '''
Every conformal (diffeomorphism covariant) net on the circle has the split property.
'''
source = "Vincenzo Morinelli, Yoh Tanimoto and Mihály Weiner, Conformal covariance and the split property, arXiv:1609.02196."
locator = "Theorem 5.4, p. 21."
quote = "A conformal net (A, U, Ω) on the circle automatically has the split property."
local = "refs/covariance/morinelli-tanimoto-weiner-1609.02196.pdf"
status = "candidate"
lean = "hypothesis"

[[truth]]
id = "mobius-net-modular-structure"
statement = '''
Let $A$ be an irreducible local Möbius covariant net on $S^1$ with positive energy and vacuum $\Omega$. Then $\Omega$ is cyclic and separating for each $A(I)$, the modular group and conjugation of $(A(I),\Omega)$ are $\Delta_I^{it}=U(\Lambda_I(2\pi t))$ and $J_I=U(r_I)$ in the sign convention of the source, $A(I)'=A(I')$, and the $A(I)$ are type III$_1$ factors unless $A(I)=\mathbb C$ for all $I$.
'''
source = "Yasuyuki Kawahigashi and Roberto Longo, Classification of local conformal nets. Case c < 1, arXiv:math-ph/0201015v3."
locator = "§2.1, equation (1) and the text around it, p. 6. With proofs in Longo, Lectures on Conformal Nets II, Theorems 6.2.2 and 6.2.3, pp. 88–89."
quote = "This immediately implies Haag duality: A(I)′ = A(I′), I ∈ I, where I′ ≡ S¹ ∖ I."
local = "refs/virasoro/kawahigashi-longo-0201015.pdf"
status = "candidate"
lean = "hypothesis"
notes = "The lecture notes write Δ_I^{it} = U(δ_I(−2πt)). The two sources orient the dilations differently. No argument in this report uses the sign."

[[truth]]
id = "split-net-finite-uncountable-dichotomy"
statement = '''
Let $A$ be a local conformal net with the split property all of whose irreducible sectors are finite-dimensional. Then $A$ is completely rational or has uncountably many irreducible sectors. A split local conformal net with finite $\mu$-index is strongly additive.
'''
source = "Roberto Longo and Feng Xu, Topological sectors and a dichotomy in conformal field theory, arXiv:math/0309366v3."
locator = "Theorem 4.9, pp. 20–21, and Theorem 5.3, p. 24."
quote = "Let A be a local conformal net with the split property. If μ_A is finite, then A is strongly additive (thus completely rational)."
local = "refs/sectors/longo-xu-dichotomy-0309366.pdf"
status = "candidate"
lean = "hypothesis"

[[truth]]
id = "virasoro-duality-failure-above-one"
statement = '''
For the Virasoro net with central charge $c>1$, Haag duality on the line fails: for a bounded interval $I$ the algebra generated by the two half-lines of $\mathbb R\setminus I$ has a commutant strictly larger than the algebra of $I$. So the net on the circle is not strongly additive.
'''
source = "Detlev Buchholz and Hanns Schulz-Mirbach, Haag duality in conformal quantum field theory, DESY 90-040 (1990); Rev. Math. Phys. 2 (1990) 105–125."
locator = "§4, equations (4.8)–(4.18), preprint pp. 17–19, central charge c = 1 + 12x² with x ≠ 0."
quote = "It will turn out that this inclusion is proper if x ≠ 0, i.e. Haag duality fails."
local = "refs/controls/buchholz-schulz-mirbach-desy90-040.pdf"
status = "candidate"
lean = "none"
notes = "Read from the page images of a scan of the preprint, not from the journal. The last sentence of the statement is our consequence, by duality on the circle."

[[truth]]
id = "abelian-current-net-sectors"
statement = '''
For $\ell$ smooth with support in an interval, $W(f)\mapsto e^{i\langle f,\ell\rangle}W(f)$ defines a localized representation of the abelian current net. Two of them are equivalent if they have the same charge $\int\ell$. The charges add under composition, and the net is not completely rational.
'''
source = "Marcel Bischoff, Models in boundary quantum field theory associated with lattices and loop group models, arXiv:1108.4889."
locator = "§3.3.1, p. 9."
quote = "We note that because there are infinitely many sectors (with dimension 1) the index of the inclusion (1) is infinite and the nets cannot be completely rational."
local = "refs/controls/bischoff-1108.4889.pdf"
status = "candidate"
lean = "none"
```
