# Review 1 of static-stage-tower
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6. 2026-12-23. Read at commit 4ecaaae1.
Verdict: ACCEPT

The Lean proof was taken as built and checked, as the task says. This review compares the statements: interface, Lamport statement, Lean, database, and the source
`research/static-tower.md` §2 ⟨1⟩1 and ⟨1⟩2 at ef53f4f. The steps were read once and not re-derived in full. Nothing was built here.

## Findings
1. **nit**, output **tower**: the collar of a step is not exported for the chosen `α k`. The source claims a growth of at most 2(2+hw)/n_k over all later steps. **tower** and **static**
   give only the eventual locality of `Local`. This is the form of lattice-stage-tower and it is all that static-vacuum-model asks for, so nothing is wrong, but a reader may take
   "local structure" for the bound of the source. Repair: in `notes`, "The collar of one step is in **step**. **tower** states only eventual locality, not the bound 2(2+hw)/n_k of ⟨1⟩2."
2. **nit**, `static-code` in `db/definitions/static.toml`: the text does not say that the types of the chain letters are arbitrary (Lean has any `S`), nor that n, d ≥ 1. Repair: "Let n, d ≥ 1 and S a set.
   For maps b indexed by the letters of the chain with the spin letters of the ring of links for n and d and the types S, ...".
3. **nit**, `static-code` for R = 0: the group word is empty, so all spin words go to one vector. The definition is harmless there, since **isometry** assumes R ≥ 1 and a static schedule has R_k ≥ 2.
   Repair: add to the notes "Meant for R ≥ 1."
4. **nit**, interface text of **step**: L is both the circuit and its operator, and the maps α are called star homomorphisms without "unital", which Lean and the Lamport statement have.
   The collar is w here and c in `lamport.tex`, where w is the slot word. Repair: write O_L (`bin-circuit-operator`), "injective unital star homomorphism", and c.
5. **nit**, output **tower**: the hypothesis that χ_k is a unit vector is needed for k = 0 only. The condition on μ_k and χ_k makes χ_{k+1} the image of χ_k under a tensor power of an isometry,
   up to the relabelling of pairs of children, so its norm is the same. A redundant hypothesis, satisfied in both uses. No repair needed.
6. **nit**, `python3 scripts/db.py check` reports `tex/all.tex` and `dag.md` as stale at this commit, and nothing else. Repair: `db.py build` when landing.

## Checked
- **step against the source.** Isometry V, unital injective α on the full natural-family algebra (`StageAlgebra`), π(α(a))V = Vπ(a) at the unit puncture, and VΓ = Γ'O_L are the two equalities (2) of ⟨1⟩1
  for one step. One parent isometry per parent, which may depend on the parent, then the layers, is `BinCircuit`. The retained sites are the first t of the 2s, as in the source.
- **Collar.** The k parents from j are the 2k children from 2j, and c = q(ℓ-1) children are added at each end. So the image lies in the 2k+2c children from 2j-c, which is s(2k+2c) sites from s(2j-c),
  as stated. An angular collar of a general arc is at most one parent for the rounding plus c children, (1+c/2)/n_k ≤ (2+hw)/n_k with h = q, w = ℓ. So the output is at least as sharp as ⟨1⟩2.
  s(2k+2c) < ms is the source's "whenever the enlarged arc is proper". It implies k < n, so the second numerical hypothesis tk+(nt-tk) = nt is automatic and serves only as an index. For ℓ = 0 the
  subtraction gives c = 0, which is right, since all gates have empty runs.
- **Splitting condition.** The columns of μ orthonormal is exactly what the prescribed pair vectors need to be orthonormal like the old group letters. The condition on χ is the matrix element of μ^{⊗n}χ = χ'
  with parent p on the children 2p, 2p+1, the convention of `bin-circuit`. The conjugate is on the first factor and the index order is that of `BinCircuit.hasSum_pair`. One μ for all parents is enough for both codes.
- **Product code.** Λ = Λ' = one point, μ = 1, χ = χ' = 1: every sum has one term, both conditions read 1 = 1, and χ is a unit vector. The only condition on the sizes is t ≤ 2s, which the strict
  inequality of the schedule gives. No divisibility enters. Orthonormal copies exist for a static schedule by static-schedule.exists, and D, D' and the vacancy come from a unit site as in the first tranche.
- **Clock code.** `exists_markSplit` (mark-wave.split) states literally the two hypotheses for Λ = Option (Fin R), χ = `markWave n R`, χ' = `markWave m R'`, under R | 2R', and `markWave_norm` the unit vector.
  `refinement-step.step` now runs through the same helper with them. I also computed both conditions for (n,R,R') = (1,1,1), (1,2,1), (2,2,1), (2,2,3), (2,3,3), (1,4,2), (2,4,2). The errors are below 1e-15.
- **Degenerate cases of step.** n = 1, m = 2 has the pair (l'(0), l'(1)). d = 0 gives a zero spin space. Λ empty gives Γ = 0 and χ' = 0, and V and α still exist. Λ' empty with Λ nonempty contradicts the
  condition on μ. χ need not be a unit vector in **step**, correctly. In **tower** the unit vector excludes empty Λ_k.
- **tower and static.** The comparison maps are Γ_kT_k. In Lean `S.V`, `α`, the intertwining and `Local` belong to the same tower, and `L.arc k I` is `latticeArc` of the ring with n_kt_k sites, for every proper arc.
  The conclusion of **static** matches the fields `tower`, `α`, `injective_α`, `intertwine`, `loc`, `Λ_eq`, `V_comp`, `arc_eq` of `StaticVacuumModel` term by term. No Hamiltonian is claimed, and the remark says so.
- **isometry.** The first-block letters (x,0) differ for different x, and the empty letter fills the other R-1 blocks. n, d ≥ 1 are instances in Lean. The case m = 0 is excluded by the copies: there are at least two letters.
- **Database.** `static-code`: spin with the zero label on the first block, `.inr none` on the rest, `blockPowerIso`, one register state with amplitude 1, target n(Rm) sites: same as Lean up to findings 2 and 3, and the map C
  of A21 §1, the zero edge labels of `linkRingInsert` followed by the empty registers of `chainInsert`. `static-schedule`: every field of the structure is in the text, with the types equal to pairs of link letters,
  the same strict inequality and one constant for all k. The note on divisibility is right against `lattice-schedule`. `static-schedule-size`: n_k(R_km_k), as in Lean.
