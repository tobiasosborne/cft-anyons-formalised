# Review 1 of centre-multiplicity-count
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **minor**, step <2>1 of <1>3, and `module.toml`, inputs: that the adjoint of a morphism of the unitary centre is again a morphism of
   it is justified with `unitary-centre`, whose entry does not say so. The database has the entry `unitary-centre-adjoint`. Add it as an
   input and cite it in <2>1. The adjoints of the `t_k` in <1>4 <2>2 use the same fact.
2. **nit**, `module.toml`, type of `count`: only `(d X : C)` is bound. `S`, `Z` and their hypotheses are left to the prose statement. The
   Lean statement needs `Simple`, pairwise non-isomorphic and complete for `S` in `C` and for `Z` in `(Center.isUnitary C).FullSubcategory`,
   and no dual objects or pairings, which the proof chooses itself.
3. **nit**, `module.toml`, notes: "for standard solutions or any others" holds for step <1>1 only. The cited `induced-half-braiding.exists`
   asks for standard solutions, as the remark in `lamport.tex` says correctly.
4. **nit**, `module.toml`, statement: a comma is missing after $z_l=(a_l,e_l)$.
5. **nit**, for the Lean prover, <1>6: the adjoint is only conjugate linear, so a ℂ-linear equivalence does not apply. Use a semilinear
   argument, or two inequalities from images of bases. The additivity in <1>4 needs `Module.Finite` for the morphisms of the centre. It
   follows from the injective linear map to the morphisms of `C`.
## Checked
- **Statement against the source.** It is the equality case of the dimension count in L3 item 1 of `research/tube-paths.md`, with the same
  spaces Hom(d a, a X), Hom(Fz, X) and Hom(d, Fz). No dimension function enters. The use in `seam-path-unitary` has the same form.
- **Vec_G, by hand and by script** for Z/2, Z/3 and S_3, all d = g and X = h. The left side is the number of s with gs = sh. The right side is
  the sum of (dim π)² over the irreducible π of the centraliser of g, if g and h are conjugate, and 0 otherwise. Both are the order of the
  centraliser, so |G| for d = X in the abelian case, where the |G|² simple objects of the centre lie |G| over each g.
- **Rep(G), by hand** for every finite G: both sides are the sum over h of the conjugate of χ_d(h), times χ_X(h), times |Z(h)|/|G|.
- **Fibonacci and Ising, by script**, with the simple objects a ⊠ b of the centre and F(a ⊠ b) = a ⊗ b. The matrices in (d, X) agree:
  [[2,1],[1,3]] and [[3,0,1],[0,4,0],[1,0,3]].
- **Zero objects.** For d = 0 or X = 0 both sides are 0. In the proof I(0) = 0 and K is empty, which <1>4 allows. The lists S and z contain
  no zero object, as simple objects are nonzero.
- **<1>1.** Both composites re-derived. They give (1 ⊗ R*)(η ⊗ 1) = 1, the adjoint of the first conjugate equation, and
  (R* ⊗ 1)(1 ⊗ η) = 1, the second. The source and target of both maps are right, and so is the side on which S_i' appears.
- **<1>2, <1>4.** The maps are linear and inverse to each other. In <1>4 the first count is in the fusion category and the second in the
  centre. The t_k and their adjoints are morphisms of the centre, so the second bijection stays in it.
- **Centre and unitary centre.** The unitary centre is a full subcategory, so the universal property over the Drinfeld centre, applied to
  z = z_l, counts exactly the morphisms I → z_l of the unitary centre. Schur (<1>3) is used only for simple objects of the unitary centre,
  for which `centre-semisimple.simples` gives scalar endomorphisms.
- **Hypotheses of the inputs.** `induced-half-braiding.exists` needs a complete list of pairwise non-isomorphic simple S_i with standard
  solutions. The list is a hypothesis here, and `standard-duals-exist.exists` gives the solutions. Its unit, decomposition and universal
  property are used as stated. `centre-semisimple.simples` is accepted and is used only for the decomposition and the scalar endomorphisms.
- **Conjugate linearity.** The only conjugate-linear map used for a dimension is the adjoint in <1>6. It is used as such, and it preserves
  dimensions. The bijection of <1>5 is g ↦ gι, which is linear.
- **Conclusion.** The factors dim Hom(I, z_l) = dim Hom(X, a_l) = dim Hom(a_l, X) and dim Hom(d, a_l) are in the right places. The prose proof
  is the same argument.
