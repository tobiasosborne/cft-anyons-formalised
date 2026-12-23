# A real chiral net in Lean: the even part of one real fermion

Approved by the advisor on 2026-12-22 (Tobias: yes to a real conformal net as an example). The design with all proofs on paper is
`modules/chiral-example/proposal.md`; its module numbers M1 to M17 are used here. Drafts: `scratch/chiral-example/` (ignored by git, do not delete).
The rules of the wave in `briefs/wave-christmas.md`, first section, hold here too, and `briefs/orchestrator.md`.

**Target.** `exists_chiral_example`: a `LocalMobiusNet` that satisfies every hypothesis of the chiral case of `uniformInverse_completelyRational`, with
arc algebras that do not commute, every hypothesis proved in Lean and no literature theorem as input. It is then the first non-trivial net to which the theorem applies.

## Rulings

1. **The name.** We say "even part of the real free fermion". That this is the Virasoro net at c = 1/2 (Ising) is not proved and is said only as literature, with a source.
2. **No upstream row.** These modules have none; `notes` names this brief and the proposal. The usual review of the Lamport proof applies. A module of at most 20 steps
   that is general mathematics of ForMathlib kind (M1, M5, M6, `exists_absorption`) may go to Lean directly after its interface: Lean is the review, the Lamport proof can be short, and
   the interface says `review_waived = "briefs/chiral-example.md ruling 2"`, without `rows`.
   Review waived: `alternating-standard-subspace`, `arc-uniqueness`, `oscillatory-fourier`, `hilbert-schmidt-absorption`, `majorana-heat`.
   The statement check stays.
3. **Definitions.** `IsFockRep`, `IsEvenPart`, `evenAlgebra` as drafted in `Statements.lean` are approved in substance (tranche *fock*). `majoranaSpace` becomes a `ClosedSubmodule ℝ`, or
   comes with the lemma that identifies it with one, so that `StandardSubspace` applies; `IsMajoranaVector` stays (tranche *arcs*). Each gets its example with it: the Fock representation exists (M2a).
   State everything for a general one-particle space where that costs nothing, so that n fermions follow later. No definition of the library changes.
4. **Order.** M1, M2, M5, M6 and the absorption start at once. M4 and everything that rests on §§3.2, 3.3 wait for the independent review of the proposal, which runs in parallel and
   goes to `modules/chiral-example/review-1.md`. A blocker there comes to the advisor.
5. **Early tests** come first in each tranche: the degree induction of M4; `exists_absorption`; M6 for one diffeomorphism; whether the outputs of `diffeo-unitaries` suffice for M8;
   descent of `SL(2,ℝ)` to the library's `PSL`. Say early what fails.
6. If the direct split proof fails, stop and report. The fallback with the truth `trace-class-implies-split` as a hypothesis is the advisor's decision, since it changes what we claim.
7. A finite two-interval index is shown as a bound with constant 1/4. Since 52409297 (`majorana-index-four`) we may write "the best constant is 1/4", and "two-interval index
   four" only in the sense of Pimsner and Popa. Nothing is said on an index in the sense of Jones, Kosaki or Longo.

## Tranches

| Tranche | Modules | Then |
|---|---|---|
| **fock** | M1 `alternating-standard-subspace`, M2a `fock-representation-exists`, M2b `fock-representation-rules`, M3 `shale-stinespring`, M4 `even-duality` | M15 `majorana-split`, M16 `majorana-two-interval` |
| **arcs** | M5 `arc-uniqueness`, M6 `oscillatory-fourier`, M14a `hilbert-schmidt-absorption`, M7 `majorana-one-particle`, M8 `spinor-diffeos`, M9 `spinor-mobius` | M14 `split-rotation`, M11 `majorana-heat`, M10 `majorana-even-net`, M12 `majorana-duality`, M13 `majorana-implementers`, M17 `majorana-completely-rational` |

Database files: `db/definitions/fermion.toml` and `db/notation/fermion.toml` for both, entries of *fock* first; land them early and in one commit each. Three worker slots per tranche, at most
two worktrees each. The two orchestrators agree on interfaces directly.
