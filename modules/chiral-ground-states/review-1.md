# Review 1 of chiral-ground-states
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

No blocker, no major, 3 minor, 5 nits. The four outputs are true as stated, words and Lean types agree, and every step follows. The minors are remarks that are wrong or too strong as written. No Lean type changes.

## Findings

1. **minor**, last sentence of the statement of lattice, and limit (1) of the notes: "a cat state obeys both bounds too". This is true if the algebras of the arcs contain all spin operators. The length bound is false for flip-symmetric arc algebras, and the statement has just said that the gates here are symmetric. For x, y on disjoint arcs that miss at least one site, both commuting with the global flip, (|0…0⟩+|1…1⟩)/√2 gives ω(xy) = ⟨0…0|x|0…0⟩⟨0…0|y|0…0⟩ = ω(x)ω(y). If the arcs cover all sites, the covariance is at most ‖x‖‖y‖ and the gaps are at most one site long. So the correlations decay with ξ = 1, C = 3, p = 0 on every ring, against the length bound for large M. The argument for the depth bound also gives nothing there, because it needs correlated operators on separated arcs; whether that bound holds was not decided.
   Repair, in both places (and in lamport.tex): "a cat state on a ring of spins, with all operators on the arcs as local observables, obeys both bounds too". The Lean docstrings need the same words.

2. **minor**, notes, "The full nets of L94 (time-zero nets on the cylinder) are not covered: their rotation is a space translation without positive energy". This is false as a statement on all of them. A Möbius covariant net on the circle viewed on the cylinder (chiral-cylinder-net) is Möbius and time covariant, and its time-zero net is the net itself (`CircleNet.timeZeroNet_toCylinderNet`), so lattice applies to it.
   Repair: "are not covered in general: the space rotation of a time-zero net need not have positive energy, and then reeh-schlieder does not apply. If the time-zero net is the underlying net of a Möbius covariant net on the circle, as for a chiral net viewed on the cylinder, lattice applies."

3. **minor**, notes, "The hypotheses on the net are gone except dim H ≠ 1, which is needed". The trivial net shows this for length and depth, which speak of every converging family. For lattice it shows nothing: lattice asserts that some tower and some model exist, and for the trivial net the vacuum may be encoded by a correlated spin vector. Whether lattice holds in dimension 1 is not decided by the argument given.
   Repair: "needed for length and depth"; for lattice say that the proof uses it and that necessity is not claimed.

4. **nit**, statement of length: "The constant c₀ and the first index depend on δ, C and p, not on ξ" reads as a complete list. They also depend on the net and the states. Say "may depend on everything except ξ".

5. **nit**, statement of lattice: "the underlying net with the rotations of A" does not fix the parameter. The type has R(x) = U(rotation by the angle 2πx). Write "with R(x) the rotation of A by x turns", as uniform-inverse does.

6. **nit**, notes on lattice: the bounds are for all ψ_k that are ground vectors, and nothing says that there are any. There are: the neutral ring is finite-dimensional and not 0 (it receives T_kΩ through the site code), and π_k(h_k) is self-adjoint, so its lowest eigenvalue has a unit eigenvector. One sentence in the notes would settle the question of vacuity.

7. **nit**, step ⟨2⟩3: correlation-length-bound.ground_states also asks for finite-dimensional stages. The neutral rings are (\dref{neutral-ring}); Lean finds it by instance.

8. **nit**, Lean docstring of the module: "one half, the largest distance of two arcs in turns". One half is the supremum and is not attained. The notes have it right.

## Checked

**length.** ⟨1⟩1 recomputed: with a = 0, b = 1/2 − r, c = 1/2, d = 1 − r all six conditions of separated-arcs hold for 0 < r < 1/2. In the other direction, arcs separated by r > 0 have (b−a) + (d−c) + 2r ≤ 1, so r < 1/2, and "no two arcs have a larger distance" is right. With δ < r < 1/2 the hypotheses of correlation-length-bound.length are met in the stated order; c₀ comes before k, and ξ after k. M_k = 0 gives 0 ≤ ξc₀. The trivial filter gives an empty claim, as recorded at vacuum-representatives. C ≤ 0 and p < 0 are allowed and harmless. The hypothesis δ > 0 could be dropped as in depth, but it costs nothing.

**depth.** For δ ≤ 0 the cited output still applies, because it asks only δ < δ′. For M_k = 0 Lean reads ρ/0 as 0 and the claim is 0 ≤ 2ρD. The factor 2 was rederived: each arc grows by Dρ/M_k on each side, so the gap loses 2Dρ/M_k. ϖ = 0 is allowed and harmless.

**Dimension.** finrank ≠ 1 is right: H ≠ 0 because the vacuum has norm 1, and finrank is 0 in infinite dimension. Constant nets with A(I) = ℂⁿ, n > 1, are Möbius covariant nets in the sense of the library, since a unique vacuum is not asked. length and depth hold for them too. Complete rationality excludes them, by the split property.

**lattice.** The order of the quantifiers is right and the same in words and type: dual and solution, then net and X, then tower, schedule, model and limit, then ψ and E, then δ, C, p, then c₀, then k, then ξ or the circuit. The fields used are in place: n₀ ≥ 2, local representatives and surjectivity in lattice-realisation, n_{k+1} = 2n_k in finite-spin-tower, self-adjointness in lattice-vacuum-model, isotony and locality in local-observable-tower, the heat in completely-rational-vacuum-net. The second bound on E_k makes ψ_k a ground vector.

**example.** Operators on a line commute, and the cited output gives two in every arc that do not.

**Other remarks.** Right as written:
- The condition that X generates the rotations is a hypothesis of the chiral case of uniform-inverse-completely-rational.clauses, not of uniform-inverse.main, and is not used here.
- The uniform gap is clause (7) of lattice-realisation-clauses, whose hypotheses hold here without that condition. The couplings grow by the statement of uniform-inverse. No claim in units of the couplings is made or implied.
- The gates are natural families, because the arc algebras are subalgebras of the stage algebra. The circuits are exact, because ω_k(x) = ϖ(V*xV) is asked for all x.
- Decay for operators on boundedly many sites is not excluded.

**Cat state.** Checked numerically on 6 spins: covariance 1 for two Z operators, and at most 3·10⁻¹⁶ for 200 random pairs of flip-symmetric operators on two disjoint pairs of sites.

**Inputs.** Compared by script. The \dref and \mref of lamport.tex are exactly the listed inputs. The input types equal the output types of the source modules, the statements in lamport.tex equal those of module.toml, and the four output types equal those in the Lean file. `db.py check` passes.

**Not done.** The Lean file was read, not built. The proofs of the cited modules were taken as accepted; those of length and depth were read.
