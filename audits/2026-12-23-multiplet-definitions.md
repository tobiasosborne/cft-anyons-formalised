# Definitions and statements for n real free fermions: `standard-localisation`, `majorana-multiplet-space` and seven interfaces

Independent reader of the definitions and statements, not of prose or Lamport proofs: Claude Opus 5.6, 2026-12-23, without the authors' context.

- **Read.** Branch `t3/multiplet` at `458288cc`: `db/definitions/multiplet.toml`, `db/notation/multiplet.toml`, the three Lean files behind them, `scratch/multiplet/Statements.lean`, the four
  interfaces in `modules/` and the three in `scratch/multiplet/later/modules/`. For comparison the one-fermion modules, `audits/2026-12-22-fermion-example.md`, and
  `LocalMobiusNet.IsDiffeomorphismCovariant` on `main`.
- **Checked in Lean.** Files in `scratch/multiplet-reader/` (ignored by git), listed at the end.
- Paths below are relative to the worktree, Lean paths to `lean/CftAnyons/`.

## Verdict

**No blocker and no major finding.**

| Item | Verdict |
|---|---|
| `standard-localisation` | Sound. Text and Lean agree, no field is false for the examples, no contradiction, strong enough for every lemma that uses it. One reason in the notes is wrong (finding 1). |
| `majorana-multiplet-space` | Sound. Text and Lean agree. There is no harmful instance diamond. |
| The lemmas on an abstract V | True. I proved seven of the eight in Lean from exactly the listed hypotheses; the eighth, `isDiffeomorphismCovariant`, up to two lemmas that are verified on `main`. |
| The lemmas on the multiplet | True. `one` and `localisation` are proved in Lean, the others checked on paper. |
| `net`, `example`, `realised` | They say what goal G4 says. No hidden hypothesis, no statement on so(n), a central charge, a known field theory or the value of an index. |

Nothing here is `verified`. "True" means that I have a proof, in Lean or on paper as stated in each case.

There are four minor findings and seven nits. Finding 2 will stop `db.py check` once Lean files exist, so it should be settled before the provers start.

## Findings

### Blocker

None.

### Major

None.

### Minor

**1. The notes give a wrong reason for V(∅) = 0.**

- *Where.* `db/definitions/multiplet.toml`, notes of `standard-localisation`: "V(∅) = 0 and V of the whole circle is h, by (ii) and (iii): V(∅) lies in V(I) and in V(I')."
- *Evidence.* The claim is true, the reason is not. That V(∅) lies in V(I) and V(I') is (i). That these two meet in 0 is (ii), because V(I') is the real orthogonal complement of V(I). Property (iii) is
  not used. In Lean (`Mult.lean`, `empty`): V(∅) ≤ V(∅ᶜ) = V(∅)ᗮ by (i) and (ii).
- *Repair.* "by (i) and (ii): V(∅) lies in V(∅ᶜ), its own real orthogonal complement".

**2. The new modules need helper lemmas that belong to the one-fermion modules, and may not import them.**

- *Where.* The inputs of `localised-even-duality`, `localised-even-net` and `localised-even-covariance`.
- *Evidence.* The proofs use `exists_mobius_contraction`, `mem_evenAlgebra_union_commutant_of_tendsto` and `tendsto_re_inner_zero` (`Results/Nets/MajoranaDuality/`), `IsEvenPart.exists_representation`
  (`Results/Nets/MajoranaEvenNet/EvenRepresentation.lean`), and private lemmas of `MajoranaEvenNet.lean` and `MajoranaImplementers.lean` (`exists_not_commute_evenAlgebra`, `exists_monoidHom_mobius`,
  `exists_smooth_path`, `exists_phase_of_sign` and others). None of them mentions the fermion. `scripts/db.py:352` rejects an import of "a part of another module". Declaring
  `majorana-duality` as an input would make a cycle as soon as that module "becomes the case V = majoranaSpace", as the notes plan.
- *Repair.* Move these general lemmas to files of the new modules or to `ForMathlib/`, and let the one-fermion modules import them from there. Say in the brief of the provers who does it.

**3. The docstring of `energy_one` claims more than the lemma.**

- *Where.* `scratch/multiplet/Statements.lean`, docstring of `finrank_eigenspace_energy_one`: "different numbers of fermions have different nets."
- *Evidence.* The lemma gives the dimension of an eigenspace of X. To pass from X to the net one needs that a net and its vacuum determine the Möbius representation, and so the rotations and X. That is
  literature and is not in Lean here. What follows directly: for different n ≥ 1 no unitary carries the net, the vacuum, the Möbius representation and the heat of one into those of the other. The numbers
  n(n−1)/2 = 0, 1, 3, 6, … are different for different n ≥ 1; n = 0 and n = 1 both give 0.
- *Repair.* "So for different n ≥ 1 the nets with their rotations and heats are not unitarily equivalent." The same words in the notes of `multiplet-completely-rational`, in place of "that the nets for
  different n are the same".

**4. Two interfaces rest on versions of one-fermion modules that are not on this branch and not on `main`.**

- *Where.* (a) `multiplet-diffeos` quotes `spinor-diffeos.exists` with a sixth clause, that R_g is complex linear for Möbius g, and uses `majorana-space-rigidity.scalar`. (b) The notes of `localised-even-net`
  say that `majorana-even-net.net` "has a stronger clause, for every r that is localised as u(g) is".
- *Evidence.* On this branch and on `main` `spinor-diffeos.exists` has five clauses, `majorana-space-rigidity` is `open`, and the last clause of `majorana-even-net.net` speaks of rotations only. The quoted versions
  are on `t3/diffeo`, where `spinor-diffeos` and `majorana-even-net` are `accepted`, not `verified`. The quoted type of `spinor-diffeos.exists` agrees with that branch word for word.
- *Consequence.* Clause (j) of `multiplet-diffeos` has no route from `main` today. The other three interfaces in `modules/` do not depend on this.
- *Repair.* Keep `multiplet-diffeos` out of `modules/` until `t3/diffeo` is merged, as is done now. Until then write "will have" in the notes of `localised-even-net`, or name the branch.

### Nits

**5. Property (iii) asks for more than is needed.** It holds for all sets as soon as V(I) ∩ iV(I) = 0 for proper arcs I. Density then follows from duality, as the one-fermion proof shows (`sup_mulI_eq_top`,
`Results/Nets/MajoranaOneParticle.lean:209`), and (i) carries both from arcs to all sets with interior points on both sides. Property (iii) itself is not redundant: V(S) = L²(S; ℂ) in L²(circle; ℂ) has (i), (ii) and (iv), but not (iii). No
change needed, since the structure bundles hypotheses. The second non-example is worth a line in the notes.

**6. "Infinite dimension" in `localised-even-net.noncommutative` is the same as h ≠ 0.** A standard localisation of a space of finite dimension exists only for h = 0 (Lean, `FinDim.lean`). Repair, optional: replace
`¬ FiniteDimensional ℂ h` by `[Nontrivial h]`, as in the other lemmas, and add to the notes of the definition that h = 0 is the only example of finite dimension.

**7. The name does not say that the duality is the fermionic one.** The notes explain it well. But the literature on nets of standard subspaces uses the symplectic complement, and a reader of a theorem sees only the name.
"Fermionic standard localisation" would say it. The name costs nothing to change now. It is fair as it stands, and I found no such notion in Mathlib (which has `StandardSubspace` but no nets of them) or in
`db/definitions/`.

**8. "Even" should be explained once.** The net is the part that is even under the total parity. For n ≥ 2 it contains the products of two different fermions and is larger than the net generated by the n one-fermion nets.
These products are what `energy_one` counts. One sentence in the notes of `multiplet-completely-rational` would prevent the other reading.

**9. A universe name is missing.** `Statements.lean:375` uses `Type u` after `universe u` has gone out of scope with `end CftAnyons`. The file compiles only because a call of `lean` on a single file does not
read `autoImplicit = false` from the lakefile. With that option it fails there with "unknown universe level `u`", and nowhere else. So no variable in the statements is a misprint that Lean bound silently. Repair: `universe u v w`.

**10. The symbol ℓ²(ℕ)^ι is introduced inside the definition `majorana-multiplet-space`**, but `majorana-multiplet.basis`, `multiplet-diffeos.exists` and `multiplet-completely-rational.net` use it before or without a
reference to that definition. Repair: a `\dref` at the first use, or an entry in `db/notation/`. In the same notes "For one index it is majorana-space" needs "up to the identification of ℓ²(ℕ)^ι with ℓ²(ℕ)".

**11. `finrank` is 0 also for infinite dimension.** For n = 1 the last clause of `example` reads 0 = 0 and by itself does not exclude an infinite-dimensional eigenspace. The trace-class heat in the same statement does. No change needed.

## What I checked

### A. `standard-localisation`

- **Text against Lean.** (i) to (iv) agree with the fields word for word: the finite difference, measurability of S only and not of T in the union, interior points of S and of Sᶜ, the order of quantifiers in (iv). `ᗮ` is the
  complement for Re⟪·,·⟫, and `⊔` is the closure of the sum. (ii) is two fields, as the notes say.
- **Examples.** `one` and `localisation` are proved in Lean with the literal statements (`Mult.lean`). So the fields hold together for one fermion and for every finite ι, the empty one included, and are not contradictory. This
  includes the common arc in (iv), for which ι must be finite. For h = 0 everything holds trivially, and no lemma is wrong there.
- **The non-example** L²(S; ℝ) in L²(circle; ℂ) is right in every detail: (i), (iv) and additivity hold, iL²(S; ℝ) is real orthogonal to V(S), and V(S) + iV(S) = L²(S; ℂ) is not dense.
- **Arc duality** V(I)ᗮ = V(I') follows from (i) and (ii), in Lean.

### B. `majorana-multiplet-space`

- `ClosedSubmodule ℝ (PiLp 2 …)` finds the componentwise real structure `WithLp.instModule`, not the one that comes from the complex Hilbert space. The two are equal by `rfl` at the transparency of instances. The same holds
  for the topology, and `majoranaMultipletSpace ι` fits `IsStandardLocalisation` at that transparency (`Diamond.lean`). So neither `rw` nor instance search should get stuck on it.
- The real inner product is Re⟪x, y⟫ = Σᵢ Re⟪xᵢ, yᵢ⟫. The complement, the closed sum and multiplication by i act component by component (Lean).

### C. The lemmas

**Abstract V.** I replaced `majoranaSpace` by V in the one-fermion proofs, let Lean say which properties are used, and checked the result against the literal statements of `Statements.lean`.

| Statement | Result |
|---|---|
| `isHaagDual`, `isStronglyAdditive`, `exists_gaps_twoArcDual` | proved in Lean, standard axioms only |
| `hasSplitProperty`, `exists_isNormalExpectation_twoArcDual` | proved in Lean, standard axioms only |
| `exists_localMobiusNet`, `exists_not_commute` | proved in Lean, standard axioms only |
| `isDiffeomorphismCovariant` | proved in Lean up to clause (iii) of the definition and the diffeomorphism of a Möbius map. These are `fixed-arc-implementers.commutant` and `mobius-diffeo.mem`, verified on `main` and declared as inputs. |

- **The clause on W in `localised-even-net.net`** is true as stated: W is the second quantisation of u(g), which is unique. The remark that the clause for every r localised as u(g) is false for several fermions is right:
  a constant orthogonal matrix O preserves every V(S), and Γ(O) is not the identity on the even part if n ≥ 2.
- **Hypothesis (f) of `localised-even-covariance`** is what the proof needs, and σ may depend on s. It must, because s and −s have the same Möbius map and u(−1) = −1. It gives U(g) = z·U₀(m) through hypothesis `hU`. No continuity of u is needed.
- **Clause (j) of `multiplet-diffeos`** is true: u(s)⁻¹R_g is complex linear and preserves every localised space of one fermion, so it is a real scalar and an isometry. The sign is the same in all components because it does not
  depend on the vector. The same holds for the signs in (f), (g) and (i).
- **Signs and energies.** The matrix g_θ is the one of `mobiusRot_matrix`. Together with u(−1) = −1 the hypotheses force E_k ∈ ½ + ℤ, so E_k ≥ 0 means E_k ≥ ½, and the basis vectors have the energies n + ½. Consistent.
- **`energy_one`.** Every mode has energy at least ½, so energy 1 needs two modes (0, i), (0, i′) with i ≠ i′, and four modes have at least 2. The dimension is |ι|(|ι|−1)/2, also for ι empty. No finiteness of H is hidden: b is a Hilbert basis.
- **`sum`, `basis`, `split`** are true on paper. In `split` the Hilbert–Schmidt sum is |ι| times that of one fermion, and it does not depend on the basis.
- **Degenerate cases.** h = 0 is excluded where the one-fermion proof picks a nonzero vector, and the statements hold there too. ι empty is excluded in `net`, `example` and `realised` only.

### D. The final statements

- The derivation in `Statements.lean` compiles, and `sorry` occurs only in the lemmas of part C. Its copy of `IsDiffeomorphismCovariant` is the definition on `main`.
- **Hypotheses.** Only `IsFockRep c Ω`, `IsEvenPart c Ω j` and ι finite and nonempty. `DecidableEq ι` is no restriction. `example` has only n ≥ 1, and constructs the Fock representation.
- **Against goal G4.** Local Möbius-covariant net with the right arc algebras, `IsCompletelyRationalVacuumNet` with the rotations of the net, diffeomorphism covariance and the headline theorem: all there. Unique vacuum, the energies and
  the dimension of energy 1 are additions, stated in the words too.
- **`realised`** is the chiral case of `uniform-inverse-completely-rational.clauses` word for word. The net and the heat are chosen before the category and the site, as the last sentence of the text says. The notes repeat the limits of the theorem.
- **Words.** "The even part of n real free fermions" throughout. Nothing on so(n), a central charge, sectors or a known model. 1/4 is called a bound, and "no value of an index is claimed" is there.

### E. LaTeX against Lean

- All 18 output types are the statements of `Statements.lean` (compared by a script). I compared each LaTeX statement with its type and found no semantic difference.
- All types of module inputs agree with the modules they name, except the one in finding 4.
- `python3 scripts/db.py check` passes: 412 modules, ok.

## What I did not check

- Proofs of `sum`, `basis`, `split`, `energy_one` and `multiplet-diffeos.exists` in Lean. I checked them on paper only.
- The one-fermion theorems themselves, beyond the fact that they are verified or accepted, and the proof of `majorana-space-rigidity.scalar`.
- The inside of `HasLatticeClauses`, for which I rely on the earlier audits, and Mathlib's definitions.
- Whether a net determines its Möbius representation (finding 3). I know it as literature and did not look up a source.
- The literature on nets of standard subspaces, beyond my general knowledge, for finding 7.

## Files in `scratch/multiplet-reader/`

`Duality.lean`, `Index.lean`, `Net.lean`, `Cov.lean`: the abstract lemmas, with the literal statements as `chk_…` at the end. `mk.py`, `mk1.py`, `mk2.py`, `mk3.py` make them from the one-fermion files; `mk3.py` makes all four.
`Mult.lean`: the two examples and V(∅) = 0. `FinDim.lean`: finite dimension forces h = 0. `Diamond.lean`: the instances. The provers may use all of them.
