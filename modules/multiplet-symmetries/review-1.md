# Review 1 of multiplet-symmetries, and of the new parts of localised-even-covariance and multiplet-diffeos

Reviewer: Claude Opus 5.6. Prover: not recorded in the interface (`prover` is empty). 2026-12-23.
Read at commit 6152fe36 of t3/multiplet-symmetries. No upstream row (goal G10), so the statements were judged on their own.

| Module | Scope | Verdict |
|---|---|---|
| multiplet-symmetries | in full | ACCEPT |
| localised-even-covariance | output `implementers`, ⟨1⟩17, final QED | ACCEPT |
| multiplet-diffeos | clause (k), ⟨1⟩11, final QED | ACCEPT |

## Findings

No blocker, no major, no minor.

1. **nit**, multiplet-symmetries ⟨1⟩9 and ⟨1⟩13: ⟨1⟩13⟨2⟩2 needs r_1 = 1, which is proved in ⟨1⟩9⟨2⟩1 but is not part of the claim of ⟨1⟩9. Add "and r_1 = 1" to that claim.
2. **nit**, multiplet-symmetries, prose.tex: the declared definitions `compactly-inside`, `complementary-circle-arc` and `normal-expectation` are cited in lamport.tex only. The interface is right as it is.

Not a finding on the proofs: `db.py check` at this commit reports localised-even-covariance, multiplet-diffeos and multiplet-completely-rational as changed since acceptance. The first two are the changes reviewed here.
In the third only the copied type of the input `multiplet-diffeos.exists` changed, by the appended clause (k). All three have to be accepted again.

## Checked: multiplet-symmetries

- **Statement against type.** The text in module.toml is the text in lamport.tex (script). Clause by clause the Lean type says the same. (d) quantifies over f and f' with f'_i = Σ_k M_ik f_k, which is f' = Mf. ι is nonempty and O finite in both. F and H are in one
  universe, as `localised-even-index.split` needs, and ι is in `Type`, as `multiplet-diffeos.exists` and `majorana-multiplet.split` need.
- **Extreme cases.** One fermion: O ⊆ {1, −1} and G is trivial, so (c) and (d) are clear and (e) is diffeomorphism covariance. O trivial: G = {1}. −1 ∈ O: Γ(−1) fixes Ω and anticommutes with every c(f), so it is the identity on the range of j, v_{−1} = 1,
  and (d) still holds, because it asks for some M and not for a unique one. Matrices of determinant −1 are covered, since only M^T M = 1 is used. ι empty is excluded, and has to be: then h = {0} and (b) fails.
- **Inputs.** Declared inputs and citations in lamport.tex agree in both directions, for definitions and modules. No truth is cited. The types of all 21 module inputs are word for word those of the outputs they name (script).
- **One net.** (a) to (e) are proved for the net of ⟨1⟩2. This matters, since the rotation spectrum, (N3) and the implementers all concern its representation U.
- **⟨1⟩2 to ⟨1⟩8.** Every hypothesis of the cited outputs is supplied: the four conditions on u from (a) to (d) of multiplet-diffeos, h ≠ {0}, the energies n + 1/2, and the splitting isometries for the basis δ_{n,i}. In ⟨1⟩6 the pair of arcs exists and is bounded with
  disjoint closures, and the expectation goes from the dual algebra onto the algebra of the two arcs, as finite-index asks. In ⟨1⟩7 the index ∅ is the only one with energy 0. The sum over even subsets is a part of the convergent sum. The family of the heat is x ↦ U(Rot(2πx)) and
  the hypothesis of heat-weight-spaces is on U(Rot(t)). Both are provided by majorana-heat.diagonal.
- **⟨1⟩9 to ⟨1⟩12.** Re-derived. r_M preserves V(S) because its entries are real and MajSp(S) is a real subspace. Q in (k) is only real linear, and that suffices. ⟨1⟩12 gets the commutation with u(s) from (j) and ⟨1⟩11, where the sign cancels because it does not depend on the vector.
- **⟨1⟩13 to ⟨1⟩16.** fock-isometry.even gives existence and uniqueness of v_M, uniqueness gives the group law, and the group law gives surjectivity. No circle. In ⟨1⟩15 W is not assumed unitary and need not be. The vacuum fixes the scalar.
- **⟨1⟩17 to ⟨1⟩20.** The three conditions of net-symmetry-group. The covariance rule is used for the map r_M on the set V(I), then monotonicity for r_M(V(I)) ⊆ V(I). In ⟨1⟩19 the commutation is exact, because Γ is a homomorphism and not only a projective one.
- **⟨1⟩21 to ⟨1⟩23.** The hypotheses (a) to (f) of localised-even-covariance are (e) to (j) of multiplet-diffeos in this order, and those on A are (N1) and (N3). Both Γ_M W_g and W_g Γ_M implement r_M R_g = R_g r_M, so they differ by a scalar of modulus 1. The order of the
  factors, v_M U_g = z U_g v_M, is that of clause (v) of equivariant-diffeomorphism-covariance. The same U_g serve for (i) to (iv) and for (v), and z may depend on M and g, as the definition allows.
- **Definitions.** The Lean forms of net-symmetry-group and equivariant-diffeomorphism-covariance agree with their texts and with lean/CftAnyons/Defs/FixedPointNet.lean.

## Checked: localised-even-covariance

- The hypotheses in the types of `covariant` and `implementers` are the same text up to the conclusion (script). The first conjunct of the conclusion is the body of `LocalMobiusNet.IsDiffeomorphismCovariant`, so `covariant` follows from `implementers` with the same unitaries.
- ⟨1⟩17: the Y(g) of ⟨1⟩7 are the ones in ⟨1⟩14, ⟨1⟩15 and ⟨1⟩16, so all five properties hold for one family. The last one is the construction in ⟨1⟩7, where W_g is a unitary of F onto F, as the type asks. ⟨1⟩1 to ⟨1⟩16 do not use `covariant` or `implementers`, so there is no circle.
- The statement does not claim that W fixes the vacuum. That is right, since R_g need not be complex linear.

## Checked: multiplet-diffeos

- (k) is the definition R_g = (Q_g)^ι, with Q_g an isometry of ℓ²(ℕ) onto itself by spinor-diffeos.exists. In text and type Q is chosen after g and before x and i, which is what multiplet-symmetries ⟨1⟩11 needs. For ι empty (k) holds with Q = Q_g.
- (k) is about the same family R_g as (e) to (j), because it stands under the same existential quantifier. The final QED covers ⟨1⟩5 to ⟨1⟩11, that is (a) to (k).

Not checked: the proofs of the input modules, which were taken as given, ⟨1⟩1 to ⟨1⟩16 of localised-even-covariance and ⟨1⟩1 to ⟨1⟩10 of multiplet-diffeos beyond what the new steps use. Nothing was built in Lean.
