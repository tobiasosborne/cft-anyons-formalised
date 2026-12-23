# Review 1 of orthogonal-fixed-points
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Read at commit caedbf40 of t3/orthogonal-fixed-points. No upstream row (goal G10), so the statement was judged on its own.
Verdict: ACCEPT
## Findings
1. **minor**, interface, clauses (a) and (b): the statement drops two facts that `multiplet-symmetries.exists` gives and that a reader needs in order to know which net and which group these are. (i) `j A.vacuum = Ω`: as it stands, nothing ties the
   vacuum of A, and so that of B, to the Fock vacuum. (ii) `Finite G ∧ A.IsSymmetryGroup G`: `fixed-point-net` makes sense for any group, and its notes say that only for a symmetry group is it the net of the sources. Finiteness follows from (b), since
   M determines W by cyclicity of Ω. The symmetry property does not follow visibly from (a) to (e). The statement is true without them, but weaker than the title and the prose suggest. Repair: in (a) add "and j maps the vacuum of A to Ω", in (b) begin
   with "G is a finite symmetry group of A \dref{net-symmetry-group}, and a unitary v ...". In the type add `j A.vacuum = Ω ∧` after the first conjunct and `Finite G ∧ A.IsSymmetryGroup G ∧` before the description of G. Step 1.1 already has finiteness and
   the symmetry group; add jω = Ω there, which is in clause (a) of the same input. No new argument is needed. Text in module.toml and lamport.tex together.
2. **minor**, remark, notes: "G is the image of O" is true, but it is neither an output nor derived. Clause (b) says that each member of G comes from some M ∈ O. That each M ∈ O gives a member needs the existence of W, which is
   `fock-representation-rules.unitary`. That M and −M give the same one needs `fock-representation-rules.parity`. Repair: "G consists of the restrictions of the second quantisations of the members of O (not part of the statement; by
   fock-representation-rules.unitary and .parity M and −M give the same one)", in the remark in words only, since these are not declared inputs.
3. **nit**, remark, notes: "B is A" for trivial G. B lives on K, which is then the submodule ⊤ of H. Write "B is A, up to the identification of K with H".
4. **nit**, notes, "So the common vacuum theorem holds for it": add "for the vacuum only, its sectors are not compared with Z(𝒞)", as `conformal-net-hypotheses.uniform` and `fixed-point-net.uniform` say themselves.
5. **nit**, step 1.2: "linear isometry" is used without \dref{isometry}, which is not declared either. The input `fixed-point-net.exists` asks for exactly this. Declare `isometry` and cite it there.
6. **nit**, step 1.2: the inclusion is called k, which is the summation index in (b). Another letter, for example i_K.
7. **nit**, title: n is not in the statement. Add "with n = |ι|" to the first sentence of the notes, or to the statement.

Not a finding, but an order: `fixed-point-net` is still `draft`. This module can be accepted only after it, and is conditional on the inputs of that module that are still open.
## Checked
**Text against type.** By script: the statement in lamport.tex is the one in module.toml; the types of both module inputs are word for word those of the outputs they name; the statement in the Lean file is the type in module.toml. `db.py check` passes.
Nothing was built in Lean. Clause by clause:
- Quantifiers: ι, F, H, c, Ω, j, O are given; then A, G, K, B exist, in this order. Same in both. F and H are in one universe and ι is in `Type`, as the first input asks.
- `(K : Submodule ℂ H) (_ : CompleteSpace K) (B : LocalMobiusNet K)`: completeness is a proposition, so the existential hides no choice of data. The binder makes the instance available for B. Norm and inner product of K are those of H, so "subspace" is
  meant literally. K is in universe w, as the second input asks.
- `IsFixedPointNet A G K.subtypeₗᵢ B`: `K.subtypeₗᵢ` is the inclusion as an isometry, with range K. So clause (i) of the definition says K = {ξ : uξ = ξ for all u ∈ G}, the second sentence of (c). K is determined by G, and B by A, G and K.
- (d): the five properties in another order than in the type, nothing missing. (e): `¬ Commute a b` is ab ≠ ba.

**Matrix convention.** `M.val i k` with f' i = Σ_k M_ik f_k is f' = Mf, and the f' exists and is unique for each f, so the quantifier over f and f' is the one over f. The entries are cast from ℝ to ℂ, so M is complex linear and unitary on ℓ²(ℕ)^ι and keeps
the localised real subspaces. W W' implements MM', so the set in (b) is a group and M ↦ v is a homomorphism. With the transposed convention G would be the same, since O contains the transposes. W is not asked to be unitary and need not be: W is fixed by WΩ = Ω
and cyclicity, and is then the second quantisation of M.

**Hypotheses of the inputs.** `multiplet-symmetries.exists` asks for ι finite and nonempty, a Fock representation, an even part and O finite. All are in the statement. `fixed-point-net.exists` asks for unique vacuum, completely rational, trace-class heat, Haag dual,
G finite, symmetry group, equivariant covariance, and range k = invariant vectors. The first seven are in step 1.1, the last is step 1.2. Its last claim needs dim H ≠ 1, which is step 1.3. No hypothesis is used silently.
- 1.2: K is an intersection of kernels of bounded operators, so it is closed and complete. Finiteness of G is not needed here.
- 1.3: right. In Lean `finrank ≠ 1` also covers infinite dimension, and the clause "contains a non-scalar" excludes finrank 1. A proper arc exists. H = 0 is excluded by the vacuum and is not needed.

**Attempts to refute.**
- One index: O ⊆ {1, −1}, G trivial, K = H, B(I) = A(I). (e) is then the noncommutativity of the even algebra of one fermion, which holds. O = {1} and O = {1, −1} for any ι: the same. For M = −1, W is the parity, which is the identity on the range of j.
- Small H or K: does not occur. ℓ²(ℕ)^ι has infinite dimension because ι is nonempty, and so has H. For K, take x_1, x_2, ... orthonormal in ℓ²(ℕ) and the vectors Σ_i c(e_i ⊗ x_p)c(e_i ⊗ x_q)Ω, p < q. Since c is real bilinear in these products and M is real orthogonal,
  they are invariant under all of O(n). They are nonzero and pairwise orthogonal. So K has infinite dimension for every O, in agreement with (e).
- ι empty is excluded, and has to be: then H is a line and (e) fails.
- Determinant −1: allowed, only MᵀM = 1 is used.
- Unusual F: cyclicity in `IsFockRep` makes two Fock representations unitarily equivalent with the vacuums and fields matched (`fock-representation-rules.functor`), and two even parts differ by a unitary. All clauses are invariant under both. A larger F, for example with
  a multiplicity space, is not cyclic. c is only real linear, and this is what the relation c(f)Ω + i c(if)Ω = 0 needs.

**Claims.** Title, notes and remark name no known model, no sectors and no value of the index, and say so. The words for outside are the allowed ones. Apart from findings 2 to 4 nothing goes beyond the statement.

**Citations.** All 16 declared definitions are cited in lamport.tex and all cited ones are declared (script). Both module inputs are used, in steps 1.1 and 1.4. No literature truth is used. The one term without a citation is finding 5.

Not checked: the proofs of the two inputs, which were taken as given.
