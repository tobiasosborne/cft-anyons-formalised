# G21: independent reading of a definition, its statements and a plan (central charge of a net)

Repository: /home/tobiasosborne/Projects/cft-anyons-formalised. Read AGENTS.md first. Shared checkout: change nothing in it
except your report. The branch `t3/central-charge` is checked out in
/home/tobiasosborne/.t3/worktrees/cft-anyons-formalised/central-charge. You may write there only under
`lean/scratch/reader/` (create it, it is ignored by git). Do not commit, do not push, do not delegate. Never pkill/killall.

You did not write any of this. **Try to break it.** The lemmas are `sorry`. The question is whether the definition says the
right thing, whether every statement is true, and whether the paper proofs in the plan are correct.

## Read

1. The plan: `audits/2026-12-23-central-charge-plan.md`.
2. The definition: `lean/CftAnyons/Defs/CentralCharge.lean` on the branch, with what it uses: `Defs/LocalMobiusNet.lean`,
   `Defs/LocalImplementers.lean`, `Defs/DiffeomorphismCovariantNet.lean`, `Defs/CircleDiffeo.lean`, `Defs/CellArc.lean`
   (`circleTurnPoint`), `Defs/RotationWeightSpace.lean`, `Defs/Virasoro.lean`, `Defs/MobiusAction.lean` (`mobiusRot`).
3. The statements on the branch: `Results/Nets/VirasoroGrowth.lean`, `CentralChargeModes.lean`, `FourthDifference.lean`,
   `CentralChargeUnique.lean`, `SpinorDiffeoDerivative.lean`, `MultipletCentralCharge.lean`,
   `Results/Fermion/ImplementerDerivative.lean`, `FockStressEnergy.lean`.
4. The literature report `audits/2026-12-23-central-charge-literature.md` (another worker's; the PDFs are in `refs/central-charge/`).

## Questions

- **Definition.** Is it satisfiable only by the right c? Try to find a net with two different c, or a data set (U, L) that
  satisfies the clauses with wrong operators (additive constants, sign of T(f), L_n replaced by −L_{−n}, a wrong factor 2π, L
  not preserving anything, zero space D, phases that depend on the curve). Is any clause vacuous, for example are there
  curves g for every velocity f, and does the lift F have what is silently used (periodicity, orientation)? Is the clause
  z_0 U(g_0) = 1 needed and correct? Derive the sign and the factor of f̂(n) yourself from `mobiusRot`,
  `circleTurnPoint` and covariance, and compare with the derivative formula of
  `Results/Nets/MultipletVirasoro.lean` (`exists_isVirasoro_rotationWeightSpace_multiplet`) for Möbius curves.
  Does it agree with the c of the literature, and is the docstring's claim on the twisted current J right?
- **Uniqueness, modules 1 to 4.** Check every step on paper, above all: the two-step derivative in the locality argument
  (which vectors are differentiable, which limits are strong), the claim that no unique vacuum and no irreducibility is
  used, the weights, the values s(3), …, s(−1), the fourth difference, the growth bound, and the bound O(δ) in module 3 with
  constants. Are the hypotheses of `fourth_difference_eq_zero` strong enough for the proof and weak enough for the use in
  module 4 (supports, real functions, `tsum`)?
- **Modules 5 to 8.** Is `exists_phase_hasDerivAt_vacuum` true as stated (sign of q, inverse of S, t = 0 in the filter,
  uncountable ι)? Is the uniform bound in module 6 right (amplitude after one partial integration; boundary terms: which
  functions are periodic and which antiperiodic)? Are the coefficients of X and Y right for the isometries of
  `Results/Nets/SpinorDiffeos` (compare with the matrix entries in `HalfDensity.lean`, `exists_diffeoLift_representation`)
  and for `fieldMode` and `virasoro` in `Defs/FockModes.lean`, `Defs/FermionModes.lean`? Does module 8 follow from
  modules 4, 6, 7 and results on main? Are the hypotheses on A in `hasCentralCharge_multiplet` satisfied by the net of
  `exists_isCompletelyRationalVacuumNet_multiplet`, and is the case of no fermion harmless?
- **Words.** Does any title, docstring or sentence in the plan claim more than the statement? Nothing may suggest a
  classification, a "Virasoro net" or an "Ising net".
- **The decision points**: your opinion in a sentence each, in particular curves or flows.

A short computation of your own (under a minute) or a proof or counterexample in Lean in `lean/scratch/reader/` is
welcome where it settles a point. Lean from inside `lean/` of the worktree only with
`CFTAF_ORCH=1 scripts/lake.sh env lean -DmaxSynthPendingDepth=3 -Dweak.linter.mathlibStandardSet=true FILE`, one process at a time,
never `lake` directly, no full build. Do not use the scripts in `scratch/arcs/g21`; they are mine.

## Report

Write `/home/tobiasosborne/Projects/cft-anyons-formalised/scratch/arcs/g21/reader.md`: one line with the counts of blocker, major,
minor, nit (graded as in AGENTS.md), what you proved in Lean, computed, or argued on paper only, then the findings, numbered,
with place and repair, then what you did not check. At most 150 lines, plain sentences. Your final answer to me: the one line
and the list of findings.
