# What theorem T says: `uniform-inverse-sectors` (`main`, `chiral`, `site`)

Auditor of the statement, not of the proof: Claude Opus 5.6, 2026-12-23, without the authors' context.

- **Read.** `modules/uniform-inverse-sectors/` at `9985d796` (text of `Main.lean` unchanged at `e98b8999`), the definitions it unfolds to, `briefs/l68.md`, the entries of
  `db/definitions/`, the reviews of `sector-definitions`, and upstream `research/chiral-vector.md` §§1–3. Paths below are relative to `lean/CftAnyons/` unless they start with `modules/`, `briefs/` or `db/`.
- **Checked in Lean.** Files in `scratch/audit-theorem-t/` (not tracked by git); section 8 lists them. Every lemma quoted as checked depends on `propext, Classical.choice, Quot.sound` only.

## Verdict

**The statement says what it is meant to say. I found no blocker and no major finding**: no hidden falsity, no contradiction between the hypotheses, no degenerate model that
meets the conclusion, no quantifier in the wrong place, no wrong sign. There are three minor findings and five nits. They concern an import list and the words around the statement.

**Theorem T is not proved.** Its module is `accepted`, not `verified`. The inputs `sector-lattice-limit`, `sector-clock-chart`, `sector-lower-bound` and `sector-word-limit` are `accepted` only.
"No hidden falsity" means that I looked for one and found none. It does not replace the Lean proof.

## 1. The theorem in plain mathematics

Written from the Lean text before I read the interface, the prose or the brief. I had seen the docstrings.

Fix a unitary fusion category 𝒞 and a unit site with object Y, such that every object of 𝒞 is a summand of a power of Y. **There is** a dual Y′ of Y in the unitary centre, standard in 𝒞 and
with central cup and cap, such that the following holds for every Hilbert space H.

**Supplied.**
- A net A on the circle with rotations R(x) and a vacuum heat X₀ = e^{−D₀}. In `chiral`, A is a local Möbius net, R(x) is its rotation by 2πx, and (A, R, X₀) is completely rational.
  In `main`, A is a rational vacuum net, that is with charge cancellation in place of finite index.
- A finite list of sectors S_s = (K_s, π_s, U_s, X_s, t_s), s ∈ ι. K_s ≠ 0. π_s is a compatible family of normal representations, on every proper arc unitarily equivalent to the vacuum,
  and irreducible. U_s is a strongly continuous one-parameter group that implements the rotations, U_s(1) = e^{2πi t_s}. 0 ≤ X_s ≤ 1, X_s is injective, Tr X_s^t < ∞ for all t > 0, X_s commutes with U_s.
- In `chiral` only: U_s(x) = e^{2πi x D_s} with D_s = −log X_s, for every s and for the vacuum.
- Punctures ζ_s. The family (1, ζ_s) consists of simple nonzero objects of the centre without morphisms between different members, and e^{2πi t_s} · (inverse twist of ζ_s) = 1.

**Conclusion.** The list with the vacuum added at the unit puncture (index `none`) has, **for every 0 < ℓ < 1**, one lattice model. All of this may depend on the net, the list, the ζ_s and ℓ:
one spin tower with n_k → ∞ bins, one probe, one schedule, rings of M_k = n_k R_k m_k sites with m_k = O(log(n_k R_k)), one embedding α_k and one Hamiltonian h_k in the
algebra of observables that act at all punctures at once. h_k is given by an explicit formula and is a sum of self-adjoint terms on two neighbouring blocks. For every member s of the longer list there is an
irreducible representation (G_s, σ_s) of the limit and an isometry J_s : K_s → G_s with

1. e^{−t h_k} on the ring at ζ_s → J_s X_s^t J_s† in trace norm, and σ_s(e^{−t h_k}) → J_s X_s^t J_s† strongly, for every t > 0;
2. for every ε > 0, h_k ≥ −ε at **all** punctures at once from some stage on;
3. σ_s(e^{it h_k}) J_s ξ → J_s e^{it D_s} ξ, uniformly for |t| ≤ t₀;
4. one sequence of ring rotations ρ_k by one site, with σ_s(ρ_k^{R_k m_k q_k}) J_s ξ → J_s U_s(x) ξ whenever q_k/n_k → x;
5. let 𝓜(I) be the algebra of the arc I in the limit, acting on ⊕G_s. For every proper arc I and a ∈ A(I) there is Z ∈ 𝓜(I) that commutes with all J_s J_s† and has J_s† Z J_s = π_s(a)
   for all s. If I is shorter than ℓ turns, every Z ∈ 𝓜(I) that commutes with all J_s J_s† has this form, with one a ∈ A(I) for all s.

`site` is `main` on a unit site of power one, which every 𝒞 has.

**Against the interface.** The three theorem statements in `Main.lean` and the three `type` texts in `module.toml` are the same text (compared by a script).

**Against `briefs/l68.md` §1.** All clauses a–g of §1.2 are there. I found no difference in content.

**Against upstream L68.** Differences, all of them declared somewhere, none of them hidden:

| L68 | T | Effect |
|---|---|---|
| nontrivial net | the trivial net is allowed | wider |
| unitary braided identification of the sectors with Z(𝒞) | a finite list with matching twists | much weaker hypothesis, so no conclusion about Z(𝒞) |
| (5) for all nondense arcs, in one model | equality only for arcs shorter than ℓ, in a model that depends on ℓ | weaker conclusion |
| simultaneous time averages of width 1/n_k | absent | weaker, declared |
| the vacancy insertion D and the gate product G | `V_eq` asks for some morphism D and some unitary G | weaker, declared at `Defs/SectorModel.lean:144–148` |
| the vacuum is a member of the list | the vacuum is added as `none` | same |
| ζ = X^∨, the incoming puncture | ζ_s, a source of Hom(ζ_s, Y^M), without a convention | finding 3 |

## 2. Can the hypotheses hold together?

Yes, with a sector that is not the vacuum. "Lean" means checked by me or verified on `main`.

| Hypothesis | trivial net | ultralocal net | even part of the free fermion |
|---|---|---|---|
| rational vacuum net (`main`) | Lean | Lean | Lean |
| completely rational, local Möbius net (`chiral`) | Lean, U = 1 | not a Möbius net in the library | Lean |
| `IsSectorOf`, vacuum with shifted energies | Lean | Lean | Lean |
| `IsSectorOf`, a sector not equivalent to the vacuum | none, K_s is one-dimensional | not looked for | Lean, the odd part, spin 1/2 |
| U_s(x) = e^{2πi x D_s}, also for the vacuum | Lean, by the shift | no claim | Lean |
| matching with the unit and the puncture of twist −1 over ℤ/2 | Lean | Lean | Lean |
| generating unit site | Lean | Lean | Lean |

- `hyp_chiral` proves **all hypotheses of `chiral` at once** for 𝒞 = graded Hilbert spaces of {1, −1}, ι = one point, the even part of the free fermion and its odd part. The same theorem says that no
  bounded operator but 0 intertwines the two, and that no arc algebra is commutative.
- `hyp_main_shift` and `hyp_chiral_shift` prove that for **every** rational net, **every** 𝒞 and **every** family of simple punctures that is pairwise disjoint and disjoint from the unit, a list of shifted
  vacua meets all hypotheses (for `chiral`, if the rotations of the vacuum are e^{2πi x D₀}, which it asks anyway). So the hypotheses are never void, and they say almost nothing about the relation of the net to 𝒞. The docstring of `chiral` says this correctly.
- `inst_minus_one` is the case of the trivial and of the ultralocal net with one entry.

## 3. Could a degenerate model meet the conclusion?

I found none. The clause that excludes each attempt:

| Attempt | Excluded by |
|---|---|
| zero limit space | K_s ≠ 0 (`nontrivial`) and J_s isometric |
| zero encodings | ‖j_k Λ_k ξ‖ → ‖ξ‖. **Lean** (`ring_nontrivial`): the ring at every ζ_s is nonzero from some stage on, and the numbers of sites tend to infinity |
| a ring of one point | n_0 ≥ 2, n_{k+1} = 2n_k, R_k ≥ 2, m_k > 0 |
| a constant or rescaled Hamiltonian | clause 1 for every t > 0, and the explicit formula `isSiteHamiltonian` |
| an empty filter | all limits are along k → ∞ in ℕ |
| junk value of the trace norm | it is a supremum in [0, ∞] and tends to 0 |
| junk value of `stripUnitary` | a solution always exists, and it is unique since X_s is injective and self-adjoint, so its range is dense |
| X^t outside its domain | 0 ≤ X_s ≤ 1 is a hypothesis |
| division by n_k | n_k ≠ 0 |

**Which clauses make the limit the given sector and not something smaller.** J_s is isometric on all of K_s. Clause 1 gives the whole heat of the ring, so with the trace norm also the partition function: the ring
at ζ_s has no further states at bounded energy. Clause 5 gives every π_s(a) for every proper arc, and these act irreducibly on K_s. Clause 4 gives U_s. G_s can be larger than J_s K_s. The rest has infinite energy,
and the statement does not hide it, since clause 1 has J_s X_s^t J_s† and not X_s^t.

**What is nearly empty.** Clause 1 fixes spectra that were put into h_k. Clause 5 carries the content: observables that do not know the puncture act as one net in all listed sectors.

## 4. Quantifiers

- Before the net: 𝒞, the site, then Y′ and the solution. Nothing else. After the net, the list, the punctures and ℓ: everything else.
- For one ℓ, all listed sectors share the tower, the circuits, the lifts, the probe, the schedule, α, h, ρ and the arcs. T_s, E_s, G_s, J_s, σ_s belong to s. h_k contains the E_s of all s.
- "Shorter than ℓ" means I = (a, b) in turns with a < b < a + 1 and b − a < ℓ. Every proper arc has such a form, so every single arc is covered by some ℓ < 1, but no model covers all arcs.
- The stage in clause 2 depends on ε and not on the puncture. The stage in clause 3 depends on s, t₀, ξ and ε. Clause 4 holds for each ξ, x and sequence q.
- The index s₀ in clause 5 has no influence: the arcs do not depend on it (`arc_eq`) and α is common.
- `Option ι` forces ζ_s to be disjoint from the unit. A list may contain sectors equivalent to the vacuum at other punctures. An empty list gives the vacuum alone.

## 5. Phases, signs and units

- **Twist and spin. Lean** (`turn_of_clauses`): whatever the hypotheses are, if ω · (inverse twist of ζ_s) = 1, then clause 4 forces U_s(1) = ω. So the matching condition is necessary, and with the opposite
  sign the theorem would be false for every twist that is not ±1. The sign is right.
- That `inverseTwist` is the inverse of the ribbon twist is not proved in the library, and `db/definitions/ring-annulus.toml` says so. T does not need it. A sentence about "the twist θ" does.
- Seam (paper): the wave has the phase p = e^{−2πi t_s/N} per block, N = n_k R_k, and p^N · e^{2πi t_s} = 1. The rotation by one group gives e^{2πi t_s/n_k}, which the phase of the shift of the spin words cancels.
  Lattice and net turn in the same direction.
- Units (paper): t is the angle of rotation, so the circumference is 2π and the velocity is 1. Energies are those of D_s, the vacuum has energy 0, there is no −c/24. h_k is not rescaled. In `main` nothing ties
  X_s to U_s, so t is only the parameter of the supplied heat.

## 6. What the theorem does not say

**The strongest sentence that may be used outside, once the module is `verified`:**

> Let A be a completely rational chiral net in the sense of `IsCompletelyRationalVacuumNet`, 𝒞 a unitary fusion category, and take finitely many irreducible rotation-covariant sectors of A whose
> rotation generators are nonnegative with trace-class heat. Place the vacuum at the unit of Z(𝒞) and the sectors at different simple objects of Z(𝒞), not the unit, whose twists are the full turns of the sectors. Then for
> every ℓ < 1 they are together the scaling limit of one sequence of lattice models with terms on two neighbouring blocks of O(log M) sites, on one generating site of 𝒞. The Hamiltonians are built from the supplied energies, and their couplings grow.
> Every local element of the net has one representative in the interval algebra of the limit for all listed sectors, and on arcs shorter than ℓ every local observable of the limit that reduces the sectors is one element of the net in all of them.

Until then the sentence has to begin with "We expect" or "We have a reviewed paper proof that".

**Must not be used:**
- "whose sectors realise Z(𝒞)", "the lattice realises Z(𝒞), DHR(A), fusion or braiding", "a test of DHR(A) ≅ Z(𝒞)". This also bars the words of the north star in `AGENTS.md` as a description of T.
- "the net, its sectors or its energies are derived from 𝒞".
- "ζ_s is the DHR label of S_s". The label can be the dual, and the match is by twist only.
- "one model for all arcs", or "the interval algebra of the lattice is A(I)" without "reducing" and "shorter than ℓ".
- "uniform" for more than the site, its dual and the form of the Hamiltonian.
- "translation invariant" without "by one group of blocks", "bounded couplings", "finite range", "a known spin chain".
- "Möbius covariant sectors". Only rotation covariance is asked and only rotations are obtained.
- Anything on punctures outside the list, except the lower bound.
- "sectors of full theories with their time evolution", from `main`.
- "all sectors of the free fermion": only the vacuum and the odd part are known in Lean.

## 7. Findings

No blocker. No major.

**Minor 1. `Main.lean` does not compile with its own import list.** `modules/uniform-inverse-sectors/Main.lean:12–15`. The three statements use `IsCentralPairing` and `IsTwistMatching`, which reach the file only through private imports.
Lean rejects both names in all three public statements. *Repair:* add `public import CftAnyons.Defs.PeriodicBank` and `public import CftAnyons.Defs.TwistMatching`. With them the three statements elaborate.
Checked in Lean both ways. This does not touch the content.

**Minor 2. The headline omits limits that the L94 headline states.** `Main.lean:87–103`, compared with `Results/Fusion/UniformInverseCompletelyRational.lean:40–51`. The docstring says that the energies are put in, but not that
(a) one term contains the whole truncated matrix of every D_s, (b) the weights grow like (n_k R_k)^108 and (n_k R_k)^40 (`Defs/SectorGate.lean:117–118`), (c) a term acts on two blocks of O(log M) sites and h_k has
the period of one group and not of one site, (d) only the dual site is chosen before the net. A reader of the headline alone would take the model for an ordinary local chain. *Repair:* add these four points. Also
write "for every ℓ < 1 there is one lattice model" in line 89 in place of "one lattice model … for every bound ℓ < 1", which reads as one model for all ℓ until line 101 corrects it.

**Minor 3. The orientation of ζ_s is not stated.** `Main.lean:42–49, 87–103` and `Defs/SectorsRealised.lean`. ζ_s is the source in Hom(ζ_s, Y^M), so it is the incoming puncture, and L68 puts the sector X at X^∨.
X and X^∨ have the same twist, so the theorem is correct for either. But a reader with an identification DHR(A) ≅ Z(𝒞) in mind would read ζ_s as the label of S_s. *Repair:* one sentence, "ζ_s is the source of the ring
space; under a braided identification as in L68 it is the dual of the label of S_s, and nothing here fixes this".

**Nit 1.** `Main.lean:42, 87` say "covariant sectors" and "sectors". Say once that only rotation covariance is asked, and that a sector here is a representation with its rotations and heat, not a class.

**Nit 2.** `Defs/SectorClauses.lean:95–98` lists "consequences of these clauses". They are not proved in Lean. Say "on paper". The same docstring could say that the rings grow and the relative size of the terms tends to 0, which clause (1) of L94
states and which here only follows from the fields of the schedule.

**Nit 3.** Three texts say that no sector inequivalent to the vacuum is known in Lean, which `majorana-odd-sector` has changed: `briefs/l68.md:191` and `:240`, and the notes of `covariant-sector` at `db/definitions/sectors.toml:22`.

**Nit 4.** `Main.lean:1–4` is out of date: `sector-schedule` and `sector-interval-algebras` are verified, only `sector-lattice-limit` is missing. Twenty-two lines are longer than 100 characters, three of them in this header.

**Nit 5.** `Defs/SectorData.lean:28`: K_s lies in the universe of H, and Y′ is chosen after the universes. Neither restricts anything, since all spaces here are separable. No action needed.

## 8. What was checked, and how

**In Lean**, all in `scratch/audit-theorem-t/`:
- `Statement.lean`: the three statements elaborate from the definitions on `main`, with `sorry` for the proofs. `MainImports.lean`: the failure of Minor 1. I removed the import of `sector-lattice-limit`, which does not exist yet.
- `Hyp.lean`: `hyp_chiral`. `Cons.lean`: `hyp_main_shift`, `strip_shift`, `hyp_chiral_shift`, `ring_nontrivial`, `turn_of_clauses`. `Inst.lean`: `inst_minus_one`, and the trivial net as an instance.

**On paper**: section 3 except where it says Lean; the seam, the direction of rotation and the units in section 5; the comparison with L68; the independence of s₀; the reading of clause 5.

**Not checked**:
- the proof, in `lamport.tex` or in Lean, and whether the conclusion holds in any example. The strongest evidence I have for the conclusion is that it passes the necessary conditions above;
- the inner formulas of the letters, the moves of the clock and the program gates beyond their types and docstrings (`ClockWord`, `BlockOperator`, `BinWords`). Review 3 of `sector-definitions` covers them;
- the counterexample to unrestricted compression (L68 §4), which I took from the source;
- literature on nets, and whether a net other than the three of section 2 satisfies the hypotheses.

## Summary

1. The Lean statement of T is a faithful form of `briefs/l68.md` §1. No blocker, no major, 3 minor, 5 nits.
2. T is still open in Lean: its module and four of the lattice modules below it are `accepted`, not `verified`.
3. Lean: all hypotheses of `chiral` hold together for the even part of the free fermion with its odd part, which is not equivalent to the vacuum.
4. Lean: shifted vacua meet all hypotheses, for every rational net, every 𝒞 and every admissible list of punctures. The matching therefore says nothing about DHR(A) and Z(𝒞).
5. Lean: the rotation clause forces U_s(1) = ω when ω · (inverse twist) = 1. The matching is necessary and its sign is right.
6. Lean: the rings at listed punctures are nonzero from some stage on, and their sizes tend to infinity. No degenerate model was found.
7. The limit is the given sector: J_s is isometric on K_s, the full heat converges in trace norm, all π_s(a) and U_s are recovered.
8. Only the dual site is chosen before the net. For each ℓ one model serves all listed sectors. No model serves all arcs.
9. To repair before landing: two public imports in `Main.lean`, without which it does not compile.
10. To repair before any use outside: the headline has to say that the couplings grow, that one term holds the whole truncated energy matrix, and what depends on the net.
11. To add: ζ_s is the incoming puncture, not the DHR label.
12. Section 6 has the sentence that may be used and the ones that must not be.
