# G13: independent reading of the definitions and statements on the Virasoro algebra of the fermion

Reader: Claude Opus 5.6 (xhigh), without the author's context. Orchestrator: arcs. All nine findings are repaired at commit
51819d26 of `t3/fermion-virasoro` and in `db/definitions/fermion-virasoro.toml`. In particular the final theorem now takes the net `A` as
given (finding 1) and is called `exists_isVirasoro_rotationWeightSpace`; its proof from the other statements is complete in Lean.
The advisor approved the four definitions and all statements at f732bb0c on 2026-12-23.

**Result: 0 blocker, 0 major, 4 minor, 5 nit.** No definition and no statement is false or vacuous. One sentence in a database
note is false as written (finding 4).

Read on 2026-12-23 at commit `1be5cfe9` of `t3/fermion-virasoro`, and `db/definitions/fermion-virasoro.toml` in the main checkout.
During the reading the proof of the final theorem was being filled in the worktree. Its statement and docstring did not change.

## Checks

### Proved in Lean (no `sorry`, standard axioms only)

Files `lean/scratch/reader/Reader.lean` and `Reader2.lean` in the worktree.

- `virasoro_vacuum`, in full, from the definition.
- `inner_virasoro_left`, in full, from the definition, for every ε and n.
- For ε = 0 the zero mode satisfies 2 ψ_0² = 1. The shift ψ_{k+1} belongs to ε + 2.
- The constant in L_0: if V ≠ 0, then [L_1, L_{−1}] = 2 L_0 holds for at most one constant.
- Ω lies in `finiteModeSpace (fieldMode c e)` for every sequence e. The vacuum of a net lies in the sum of its weight spaces.
- If W fixes Ω and W c(f) = c(R f) W for all f, then R is isometric (used in finding 7).
- `lie_virasoro_mode`, printed with its casts: the factor is −(m/2 + (k + ε/2)) in ℂ, with no division in ℤ.
- The final statement also elaborates with `F` and `H` in two universes (`Reader3.lean`, proof open).

### Computed exactly (own script, rational arithmetic)

The Fock space is not truncated: states are finite combinations and every sum is finite. Cases ε = 1, 3 and ε = 0, −2.
For even ε the space is Fock space ⊗ ℂ² with a zero mode of square 1/2. About 93 000 identities, none failed:

- the anticommutation relations, [L_m, ψ_k] = −(m/2 + k + ε/2) ψ_{k+m}, and the Virasoro relations for |m|, |n| ≤ 4 with (m³ − m)/24;
- ⟨L_n v, w⟩ = ⟨v, L_{−n} w⟩, and L_n Ω = 0 for n = 1, …, 5;
- L_0 is diagonal, with the sum of the occupied energies as eigenvalue, plus 1/16 for even ε;
- L_{−1}Ω = 0 for odd ε. For ε = 0, L_{−1}Ω = ½ ψ_{−1}ψ_0 Ω ≠ 0, so the restriction to odd ε in `virasoro_vacuum` is needed;
- on one-particle vectors L_0 e_n = (n + ½) e_n, L_1 e_n = n e_{n−1}, L_{−1} e_n = (n + 1) e_{n+1}.

So `IsFermionModes` is satisfiable with V ≠ 0 for both parities of ε.

### Derived on paper from the definitions

- **One-particle derivative.** On `main`, (U_g f)(z) = (β̄z + ᾱ)⁻¹ f((αz + β)/(β̄z + ᾱ)) with α, β from g⁻¹, and x_n is √2 times the
  coefficient at −n−1. For the derivative with rows (p, q), (r, −p) this gives α' = −i(q − r)/2 and β' = p − i(q + r)/2. On z^{−n−1} the
  derivative is i[(q − r)(n + ½) δ_n + ((q + r)/2 − ip) n δ_{n−1} + ((q + r)/2 + ip)(n + 1) δ_{n+1}], as stated. A numerical
  test with 40 random matrices and n ≤ 5 agrees up to 4·10⁻⁵, the size of the difference quotient error.
- **Rotation.** `mobiusRot θ` has the representative with rows (cos θ/2, sin θ/2), (−sin θ/2, cos θ/2). So p = 0, q = ½, r = −½, and the
  formula gives i L_0. The sign agrees with `rotationWeightSpace` (exp(inθ)) and with the eigenvalues exp(i(n + ½)θ) of `exists_spinor_mobius`.
- **Second quantisation.** L_0, L_1, L_{−1} map Ω to zero, and their commutators with a*(e_n) are the one-particle coefficients above. So
  the coefficients in `hasDerivAt_of_intertwine` are right. `R 0 = 1` is needed for the product rule.

### Definitions against the text and the standard notions

- All four Lean forms agree with the text: range 2k + ε > n, right-hand mode ψ_k, weight (2k + ε − n)/2, constant 1/16 for n = 0 and even ε.
- L_n is ½ ∑_r (r − n/2) :ψ_{n−r}ψ_r:, the standard operator with c = 1/2 in both the Neveu–Schwarz and the Ramond case.
- The operators for ε = 0 are those that `briefs/g12-ramond.md` §6 takes from here, with the same L_{−1} and the same 1/16.
- No duplicate was found in the library. Mathlib has no file that mentions Virasoro, fermions or the anticommutation relations.
- The Fock modes satisfy `IsFermionModes 1` on `finiteModeSpace`: ψ_kψ_jv = −ψ_jψ_kv for large k. For even ε no Fock module is claimed.

### The statements, one by one

| Statement | True | Cases looked at |
|---|---|---|
| `lie_virasoro_mode`, `isVirasoro` | yes | V = 0, all ε, m + n = 0 |
| `virasoro_vacuum` | yes, proved | Ω = 0, both parities |
| `isVirasoro_sum` | yes | empty index type (both sides 0), mixed parities, one fermion |
| `inner_virasoro_left` | yes, proved | n = 0, even ε |
| `exists_isFermionModes` | yes | e not complete; no such e exists in finite dimension |
| `finiteModeSpace_eq_span`, `dense_finiteModeSpace` | yes | repeated entries give 0, the empty list gives Ω |
| `exists_virasoro` | yes | see finding 3 |
| `virasoro_zero_eq_smul_iff` | yes | v = 0, E not real (then v = 0 on both sides) |
| `virasoro_zero_eigenvectors` | yes | v ≠ 0 is assumed where it is needed |
| `hasDerivAt_of_intertwine` | yes | n = 0: `e (n - 1)` is `e 0` with the factor 0; see finding 7 |
| `exists_spinor_mobius_hasDerivAt` | yes | n = 0 as above; see finding 2 |
| `exists_virasoro_majoranaEvenNet` | yes | see findings 1 and 3 |

No list of hypotheses is contradictory. The operators W exist by `IsFockRep.exists_unitary`.

### The final theorem on paper

It follows from the other statements and from `main`.

1. Take A from `exists_majoranaEvenNet` and u from `exists_spinor_mobius_hasDerivAt`. `IsFockRep.exists_unitary` gives the second
   quantisation W of u(g t), and the last clause of `exists_majoranaEvenNet` gives j(U(g t) x) = W(j x).
2. `virasoro_zero_eq_smul_iff` for the rotations identifies j of the weight space of n with the eigenvectors of L_0 for n in the range of j.
3. The range of j is invariant under products of two modes, so under L_0. Hence it is the sum of its eigenspaces there. By
   `virasoro_zero_eigenvectors` only integers occur. So j maps the sum of the weight spaces onto the finite mode vectors in the range of j.
4. All L_n restrict. Relations, adjoints, vacuum and derivatives pass through the isometry j.

The text claims no central charge of the net, no identification with the Virasoro or the Ising net, and nothing on the
implementers of the diffeomorphisms. The module docstring says so. That is right.

## Findings

**1 (minor). The net of the final theorem is not tied to the other results on the same net.** `MajoranaVirasoro.lean:141`, docstring line 131.
The docstring says "The net is that of `exists_majoranaEvenNet`". The statement says `∃ A` with the same local algebras and the same
vacuum. That the representation U is also the same is true, but it is not stated, and the clauses do not give it directly. So a reader cannot
combine this theorem formally with `exists_isCompletelyRationalVacuumNet_majorana`, which has its own `∃ A`.
Repair: take A as given, with the hypotheses `hA` and `hU` of `isDiffeomorphismCovariant_of_algebras_eq`
(`MajoranaDiffeoCovariance.lean:41`) and `j A.vacuum = Ω`, and conclude `∃ L`. The proof uses nothing else of A. The present theorem is then
a corollary. The smaller repair is to add the last clause of `exists_majoranaEvenNet` to the conclusion.

**2 (minor). "The representation" in `SpinorMobiusGenerators.lean:31` is a new existential.** The module docstring speaks of the
representation that moves the localised subspaces. The statement gives some u with this property, and does not say that it is the u of
`exists_spinor_mobius` (u(−1) = −1, strong continuity). It is the same one, because the localisation fixes u(g) up to a sign and SL(2, ℝ)
has no nontrivial homomorphism to {1, −1}, but this is not stated. The final theorem does not need it.
Repair: add u(−1) = −1 and strong continuity to the conclusion, or say in the docstring that the relation to `exists_spinor_mobius` is not stated.

**3 (minor). The vacuum clauses do not say that the vacuum lies in the domain.** `FockVirasoro.lean:55`, `MajoranaVirasoro.lean:156`.
"For all v in D with v = Ω" would be empty if Ω were not in D. Ω is in D in both cases (proved in `Reader2.lean`), so the clauses are not
vacuous, but the two theorems do not show it.
Repair: `∃ hΩ : Ω ∈ D, ∀ n : ℤ, -1 ≤ n → hψ.virasoro n ⟨Ω, hΩ⟩ = 0`, and the same for `A.vacuum`.

**4 (minor). A sentence in the notes of `fermion-virasoro-operators` is false for the definition as it stands.** Toml line 23: "r + const gives
the same operator for n ≠ 0." This holds for the sum over all r with the factor ½. The definition is the sum over r > n/2, and there the
weight cannot be changed: for ε = 1, n = 2 the vector a*(e_0)a*(e_1)Ω is changed by −const·Ω.
Repair: "In the sum over all r the weight r + const gives the same operator for n ≠ 0; in the sum over r > n/2 it does not."

**5 (nit). "Central term 1/2".** The central term of `IsVirasoro` is (m³ − m)/12 · z, and `virasoro-relations` calls z the central element.
Repair: "with the central element `1 / 2`" (and `N / 2`). Places: `FermionVirasoro.lean:16, 20, 39, 57`, `FockVirasoro.lean:22, 44`,
`MajoranaVirasoro.lean:34, 134`, toml line 24.

**6 (nit). "`L (-1)`, `L 0`, `L 1` generate the Möbius representation of the net".** `MajoranaVirasoro.lean:34`. The statement gives the derivatives
at the vectors of finite energy. Essential self-adjointness, and that these derivatives determine U, are not stated.
Repair: "are the derivatives of the Möbius representation of the net at these vectors".

**7 (nit). The numbers x, y, z in `hasDerivAt_of_intertwine` are less free than they look.** `FockGenerators.lean:43`. The hypotheses force
R t to be isometric, so x is real and z is the conjugate of y. The theorem is true and not vacuous.
Repair: one sentence in the docstring.

**8 (nit). `F` and `H` share a universe without need.** `MajoranaVirasoro.lean:141`. `exists_majoranaEvenNet` has two universes, and the statement
elaborates with `Type*`. Repair: `{F H : Type*}`, if the finished proof allows it.

**9 (nit). "With no other. This is part of fermion-virasoro.relations."** Toml line 24. The output states the relation with 1/16. The uniqueness is a
one-line consequence for V ≠ 0 (`reader_constant`), not a part of it. Repair: "The first half is part of …, the second follows at once."

Style: names, docstrings and tags follow the rules, and every public definition is named in the toml. The six modules named in the tags have
no `module.toml` yet, so I could not compare the statements with interfaces.

## Not checked

- The proofs, including the one being written in `MajoranaVirasoro.lean`.
- The Virasoro relations and the commutator with a mode in Lean. They are computed exactly on finitely many vectors and known from the
  literature, not proved here. `isVirasoro_sum` was argued on paper only: operators quadratic in anticommuting families commute.
- `scripts/db.py check`, `lean/scripts/check.sh` and a full build were not run.
- No literature source was opened. The comparison with the standard operators is from the formulas themselves.
