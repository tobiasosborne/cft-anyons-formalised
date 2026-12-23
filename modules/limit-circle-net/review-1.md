# Review 1 of limit-circle-net
Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6 (high). Date 2026-12-23. Read at 5f6141e3.
Verdict: ACCEPT

This file also records the independent reading of the new definition `circle-net-of-set-family`. It says what its database statement says.

## Findings

No blocker, no major.

1. **minor**, `eq` and `properties`, docstrings and notes. The heats of P are arbitrary: P enters only through its isometries. So neither theorem ties the net or ω to the Hamiltonian of
   the ring, or says that ω has energy zero. The repair that audit finding B1 proposed was "a vector of energy zero as vacuum". For the ring that fact is in `critical-ising-ring` (X ξ = ξ
   exactly if j ξ is a multiple of Ω). Repair: add to the docstring of `eq` and to the notes: "The heats of `P` are arbitrary, only its isometries matter. That ω is the vector of energy
   zero is in `exists_criticalIsingRing_limit`, not here."
2. **nit**, `eq`. The equation is stated for every B with the two properties, and existence is not part of the output. It is not vacuous, since `two-branch-net.net` gives such a B and `eq` then
   shows that it is the only one. Add to the docstring: "Such a `B` exists by `exists_twoBranchNet`."
3. **nit**, `properties`, docstring. It disclaims covariance and strong additivity. Add uniqueness of the vacuum, as in remark (2) of the proof and in the docstring of the definition.
4. **nit**, remark (1) of `lamport.tex`. "The ring is one half of the critical Ising ring" should be "The even part of the ring is one half of the critical Ising ring", as the docstrings say.
5. **nit**, `module.toml`, provenance. The rows name L83, but `source_files` lists only the files of F5, and the register at `source_commit` d0661a7 has no row L83. `lattice-limit-net` read it at
   472349c in `research/local-time-limit.md`. Say in the notes that L83 enters only through that module.
6. **nit**, `module.toml`, last sentence of the notes. The example is not the only reason for the import: `isotone` and `local` come from the same file.

## Checked

**The definition.**
- Field by field against `circle-net` and the database statement: the algebra of I is M(p⁻¹(I)), the vacuum is Ω, and the hypotheses are isotony, commutation on disjoint sets and ‖Ω‖ = 1. Isotony
  and locality of the net follow because inverse images keep inclusions and disjointness, for every map p. Nothing is hidden, and nothing beyond a `CircleNet` is claimed.
- The hypotheses have the form in which `exists_lattice_limit_net` and `limitNet` deliver them, on all subsets and not only on open ones.
- Degenerate cases agree with the docstring. If p is constant, every arc that misses the value has the algebra of the empty set. If M is scalar away from one point, so is the net. Such nets are in
  general not Haag dual, so the predicates do not come for free from the construction. No other declaration in the library makes a `CircleNet` from a family on sets.

**The map from ℝ/ℤ.** `circleTurnPoint` has period one, so its lift is well defined on `AddCircle 1`. It is a homeomorphism onto the circle (`isHomeomorph_lift_circleTurnPoint`). The site x of the ring with
n = 4r sites is the class of x/n, which goes to the point at x/n turns. So p⁻¹(I) contains it exactly if `majoranaSitesIn r I` contains the site. This is the map in the input
`majorana-ring-limit-net.net`, and no orientation or shift is lost.

**The hypotheses can be met, and the conclusions are not vacuous.**
- `exists_criticalIsingRing_limit` supplies all data at once: the Fock representations, even parts, U, V and, for every t > 0, a heat limit with the isometries V and the identity. Its restriction to the
  stages k+1 (`HeatLimit.comap`) is a P as required. The family 𝓐 is defined by its hypothesis, and ω exists by `IsEvenPart.vacuum_mem_range`. The case r = 0 is harmless (no sites, a one-dimensional space).
- Tested in Lean, no `sorry`: from the hypotheses of `exists_criticalIsingRing_limit` on the operators γ alone, a scratch file obtains all data and applies `properties`. So the hypotheses of both theorems,
  which are the same, hold together. Both theorems use only `propext`, `Classical.choice` and `Quot.sound`.
- The net is not trivial: the last clause of `two-branch-net.net` gives two operators that do not commute in every arc.
- The three existential quantifiers in the types range over proofs only. They say that isotony, locality and the norm hold, and the net does not depend on the choice.

**The words.** With Jordan–Wigner matrices for n = 4, 8, 12, 16 the ring Hamiltonian equals the periodic critical Ising chain with n/2 spins exactly on the sector where the product of the spin flips is one,
and differs from it on the other. The lowest energy on that sector is `majoranaRingGroundEnergy` up to rounding. So "one half of the critical Ising ring" is right. No text of the module claims covariance,
strong additivity or uniqueness of the vacuum. The new sentences in the docstring of `exists_lattice_limit_net` are right too.

**The example.** One system at one point with 0 ≤ h ≤ 1 and a kernel vector satisfies the hypotheses of `exists_lattice_limit_net` with r = J = g = 1 and e = 0. That the limit algebra is scalar away from the
point is marked "on paper", and holds: a strong limit of V z V* with scalars z is a scalar on the limit space.

**The proof.** <1>1 uses `interaction` for r = k+1 ≥ 1, as that input requires. <1>3 needs a proper filter, which is said. <1>4 uses the unit vacuum of a Fock representation. <2>1 is the input `net` under the
same hypotheses. <2>2 needs only that j is injective. In the QED step the other two fields of a net are properties, so the algebras and the vacuum determine it. <1>7 transports the three properties along A = B.

**Agreement of the texts**, compared by a script: both statements in `lamport.tex` equal those of the interface, the types and the Lean form of the definition agree with the Lean files, and the references of
the proof are exactly the declared inputs. `db.py check` passes.
