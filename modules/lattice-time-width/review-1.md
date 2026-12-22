# Review 1 of lattice-time-width
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

No blocker, no major, one minor, five nits. Both outputs are also proved in Lean, with the exact types of `module.toml`, from the declared
inputs only and with the standard axioms (scratch files, see Checked).

## Findings

1. **minor**, step ⟨1⟩2, substep ⟨2⟩3: the claim is true, but the cited text does not give it. The step says that the clock Hamiltonian of
   \dref{site-hamiltonian} at the unit puncture carries "the solutions of ⟨2⟩1". The database texts of `site-hamiltonian` and
   `ring-clock-hamiltonian` do not name the solution of the block. Only the Lean form does:
   `letI := tensorPowExactPairing Y Y' m` in `IsSiteHamiltonian`, and `pairing := exactPairingUnit` in `Puncture.unit`.
   *Repair:* add to the step "the site Hamiltonian is formed with the nested solution of the block (\dref{tensor-power-pairing}) and the solution
   of the puncture". The entry `site-hamiltonian` should say the same after "the ring of $nR$ blocks $Y^{\otimes m}$". That is a clarification
   of the text without a change of the Lean form, for the orchestrator or advisor to decide. Nothing changes for the Lean prover.
2. **nit**, steps ⟨1⟩9 to ⟨1⟩12: $A_k$ depends on $g$ and the notation hides it. Write $A_k^g$, or fix $g$ once before ⟨1⟩9.
3. **nit**, step ⟨1⟩11, substep ⟨2⟩1: "For $k\ge k_1$ the reason is $N_k=n_kR_k\to\infty$" is unclear. Say "$k_1$ exists because $N_k\to\infty$, by ⟨1⟩6".
4. **nit**, steps ⟨1⟩7, ⟨1⟩8 and ⟨1⟩10: the partial isometry, the summable errors and $\norm{\Cmp{k}}\le1$ come from \dref{stage-tower}, which is a declared
   input but is never cited. Cite it. Fifteen other declared definitions are not cited in the proof either (for example `stage-rotation`,
   `ring-rotation`, `central-vacancy`, `unit-site`, `extended-trace-norm`). They do no harm.
5. **nit**, module: there is no `prose.tex`, although AGENTS.md asks for level 1 before level 2. This review rests on `lamport.tex` and the proof sketch in
   `proposal.md`. The orchestrator should add the prose or note in `module.toml` that it was skipped.
6. **nit**, for the Lean prover: do not take $E_k$ and $Q_k$ on the subtype `↥(sparsePrefixSpace …)` directly. `Star` and `IsTopologicalRing` on its
   operators fail to synthesise there. Prove ⟨1⟩3 to ⟨1⟩5 for an abstract Hilbert space $\mathcal X$ with an isometry $\iota$ onto the sparse code,
   with $E=\iota^*I_kT_k$ and $Q=\iota^*K_k'\iota$, and put $\iota$ = `subtypeₗᵢ` only at the end. Avoid `rw` with `adjoint_subtypeL` in the last step, which
   times out; the pointwise equality works.

## Checked

**The statement.** It is L57 §4 for the actual rings: the source has $f\ge0$ supported in $[-1,1]$ and the width $1/n$; here $f$ is any integrable complex
weight of integral one, $1/n_k$ is `inverse_cells`, and `width` is more general. The parts of L57 §4 that are not covered (the represented averages, the heats at
inverse temperature $1/n_k$) are named in the remark or the notes. The types agree with the statements in words. `hn` is not needed, as the remark says. The weight $\bar f$ and
arbitrary $\zeta\in G$ are both in `IsTimeResolution`.

**Lean.** `scratch/review-tw2/` (local, not tracked), single files, run with `scratch/review-tw2/run.sh NAME`. All end with `propext`,
`Classical.choice`, `Quot.sound` only.

| File | Theorem | What it settles |
|---|---|---|
| `Band.lean` | `r_neutral`, `r_standard` | ⟨1⟩2, ⟨2⟩1 and ⟨2⟩3. `hS Puncture.unit` has the required type by definitional unfolding, with `exactPairingUnit` and `tensorPowExactPairing Y Y' m` on both sides |
| `Band.lean` | `r_band` | ⟨1⟩2 and ⟨1⟩6: `neutral-ring-heat.band`, `regroup` and `comparison` fit together, with one $N_0$ for all sites, blocks, copies and energies |
| `Code.lean` | `r_code` | ⟨1⟩3, ⟨1⟩4, ⟨1⟩5 |
| `Limit.lean` | `r_xi`, `r_avg`, `r_limit` | ⟨1⟩7 to ⟨1⟩10 and ⟨1⟩12, for every $\zeta\in G$ |
| `Width.lean` | `r_width`, `r_inv` | ⟨1⟩11 and both outputs. A script compared their types with `module.toml`: equal up to white space |

**The least certain step.** ⟨1⟩2, ⟨2⟩3 is right. The library already contains the same fact as the private lemma `IsSiteHamiltonian.neutral` in
`Results/Fusion/LatticeRingHeat.lean`. The Lean prover can repeat its two lines; `lattice-ring-heat` is not a declared input and is not needed.

**Hypotheses of `neutral-ring-heat.band`** (⟨1⟩6, ⟨2⟩1). $2\le n_k$, $2\le R_k$, $2\le n_kR_k$, $N_0\le n_kR_k$ and $d_k^{n_k}\le n_kR_k$ are non-strict and hold.
$\|K_k\|<n_kR_k$ is strict and comes from $\|K_k\|\le c_k<n_kR_k$, where the second inequality is strict in the schedule. $d_k\ne0$ is `d_pos`. Both standardness instances are ⟨2⟩1.
$N_0$ is chosen after $\varepsilon$ and before everything else.

**Hypotheses of `short-time-band.band`** (⟨1⟩11). $\varepsilon$ and $S$ depend on $g$ and $\rho$ only, then come $N_0$, $k_1$ and $k_0$, in this order. The constant called $g$ there is $c_k$.
It bounds $Q_k$ off the code by ⟨1⟩5, because $N_k>c_k$ and $\|y\|\le\|x\|$, and $B_k$ off the band because $\tfrac14N_k^{36}\ge2^{33}N_k>c_k$.
$S\le\eta_kc_k$ and $\eta_k\le1$ hold late, and $0<\eta_k$ always. Both spaces are finite-dimensional. $\|W_kE_k-\Lambda_k\|\le\varepsilon$ is non-strict, as required.
No sign of $B_k$ and no bound on the cutoff energies is used, so leaving out the polar step of the source is justified.

**The limit** (⟨1⟩7 onwards). The $J'$ of `vector-limit.tower` is the given $J$ by uniqueness of limits. $\Lambda_k^*j_k^*\zeta\to J^*\zeta$ in norm holds for every $\zeta$, also for those
orthogonal to $\operatorname{ran}J$, where the limit is $0$. $U_0=1$ follows from the uniqueness in \dref{strip-unitary}. The dominating function $2|g|\,\|\xi\|$ is integrable, and
$\int\bar f=1$. In ⟨1⟩12 the threshold depends on $\rho$ but the sequence $v_k$ does not, so the limsup argument is correct.

**Inputs.** Every reference in the proof is a declared input. The Lean proof imports the nine modules named in `module.toml`, definitions and `ForMathlib` files, and nothing else.
