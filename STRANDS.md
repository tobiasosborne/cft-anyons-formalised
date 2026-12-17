# Strands

The advisor owns this file. Each strand has one orchestrator (Opus 5.5) per tranche. `dag.md` has the
status of every module. Upstream labels refer to the register `research/README.md` of cft-anyons.

Rules for all strands.

- At most **3 running children** per strand. Start none while `scripts/pace.py` shows the provider you
  want over pace. Switch provider or wait.
- A tranche ends when its modules are `verified` or `rejected`, or when nothing can proceed.
  End with a report. The advisor starts the next tranche.
- Take rows in the given order, but never hold a ready module back for a slower one.
- Only rows marked `reviewed` upstream. A row marked conditional keeps its condition as an input.

## modes: one-particle waves, banks and Fock space

Goal of the strand: the even Dirac net as the limit of the free hopping chain (W23, W25, W24), then the
paired chain (W31, W36).

Tranche 1: the second-quantisation functor (the category-free part of W10: `V_S` on exterior powers,
functoriality by Cauchy–Binet, isometry, contraction, direct sums), W9 (completing an anchored isometry
to a local bank), W42 items 1 to 5 (the bank of any ratio), W43 first part, W11 one-particle statements.

## limits: criteria for scaling limits and the Virasoro algebra

Goal of the strand: the abstract route from local densities to two commuting Virasoro actions and
their integration (R1, E1, R8 to R13), with every analytic hypothesis explicit.

Tranche 1: R1 and R1′ (Virasoro from Ward identities and locality), R17 and R18 (zeros of energy filters),
R3 (range obstruction), E1 (generators from strip limits), A3 and A4 (annular certification), D1 and D2
(concentration of raw weights).

## fusion: fusion rings, unitary fusion categories and punctured rings

Goal of the strand: the categorical kinematics that the lattice models use, up to the annular
representation A1 and A2 and the anyon banks W10.

Tranche 1: the abstract fusion ring with its Frobenius–Perron character, K2 and K3 (integrality), H1 and
H2 (half-E8 rules, no braiding), K10 (least generating site) at the level of fusion rings. In parallel the
Lean design of unitary fusion categories in `lean/CftAnyons/Defs/`, which the advisor approves before
anything depends on it. Then K1, W10 items 1 and 2, K12.

## Later

Finite-dimensional gaps (W28, W51), graph models (G1 to G8), the paired chain, cluster nets, the Haagerup
series (HJ, L). The last group rests on completely rational nets and enters with its literature inputs
as hypotheses.
