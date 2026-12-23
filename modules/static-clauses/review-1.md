# Review 1 of static-clauses
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6. 2026-12-23. Read at c6cbb48e, sources at ef53f4f.
Verdict: ACCEPT

The statement is true as formalised and says what its words say. No blocker, no major. The minors concern what the
database texts leave unsaid. One of them (1) suggests a stronger conclusion that costs nothing.

## Findings

1. **minor**, `HasStaticClauses`, `static-clauses`, `static-stage-hamiltonian`: the conclusion drops $n_0\ge2$ (and
   $n_k^2\le c_k$), which the hypothesis has. `HasLatticeClauses` drops them too, but here $n_0\ge2$ matters for the meaning.
   `IsStaticHamiltonian` contains `pairEnergy n P Q = linkRing K τ`, and `cyclic-pair-energy` is defined for $n\ge2$ only;
   for $n=1$ `pairAt` is an entrywise product and no product of placed matrices. So a net could have the static clauses
   with a stage 0 whose Hamiltonian is not the one described. Only stage 0 is affected, since $n_{k+1}=2n_k$, and no clause
   depends on it. Repair: add `2 ≤ T.n 0 ∧ (∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k) ∧` before `𝓛.HasBands` and the same words in
   `static-clauses` (the proof has `hn` and `hc` at hand). If the parallel with `HasLatticeClauses` is preferred, write
   "$n\ge2$ in all uses with a meaning; $n=1$ is not excluded at stage 0" in the notes of `static-stage-hamiltonian` and
   `static-clauses`.
2. **minor**, `static-clauses`, `ring-tower-clauses`, notes of the module: what is not claimed is not listed.
   `lattice-clauses` lists it (heats at inverse temperature $1/n_k$, Gibbs correlations, sectors at punctures), the new
   entries do not. From A22 two more things are left out: the summability of the A15 distances at fixed $\beta$, which is part
   of A22.1, and the whole of A22.2 (thermal response), which only `roadmap.toml` mentions. Repair: one sentence in the notes
   of `static-clauses` and of the module: "Not among the clauses: heats at $1/n_k$, Gibbs correlations, sectors at punctures
   (at a puncture only $h_k\ge0$, locality and the period are claimed), the summable distances of A22.1, and A22.2."
3. **minor**, `ring-tower-clauses`: "$n_k$ groups of $s_k$ sites, terms on $2m_k$ sites" reads as a property of the
   Hamiltonians. In Lean `n`, `m`, `s` and `logBound` are free arguments. Nothing in `RingTowerClauses` says
   $M_k=n_ks_k$ or that $h_k$ is a sum of terms on $2m_k$ sites; clause (1) is a statement on the numbers $m_k$ alone. In
   both uses the model supplies these facts (`size`, `terms`), so nothing is wrong in `HasStaticClauses`. Repair: append to the
   notes "The definition does not tie $n$, $m$, $s$, $L$ to $M_k$ and $h_k$. The models do. Alone, clause (1) says nothing on
   locality."
4. **minor**, `static-clauses`, notes: "the couplings grow" is true but understates the price. The interaction of the links
   puts all Weyl coefficients of $K_k$, an energy of the whole ring, into the terms at every site (the notes of
   `link-interaction` say so). A block carries at least the $3d_k^{2n_k+1}$ letters of `link-letter`, so by the bound on $m_k$ the
   number $R_k$ is at least exponential in $n_k$ if $d_k\ge2$. And unlike `lattice-schedule` there is no relation at all between $R_k$ and
   $c_k$; the source says that $R$ "absorbs the strength of the supplied bond". Repair: "Every local term contains all of the
   supplied energy $K_k$. $R_k$ has no upper bound, and the terms have norms up to $2R_k^{36}$."
   *Added 2026-12-23 by the orchestrator:* the proposed sentence on every local term is false. Only the terms at the two ends of a
   group of $R_k$ blocks contain $K_k$. See finding 1 of `modules/static-uniform-inverse/review-1.md`, whose words are used now.
5. **minor**, the module: at this commit no net is known in Lean to satisfy `IsStaticallyRealised`, not even the trivial
   one. The docstring, the module notes and the remark say so honestly. I found no contradiction between the fields (see
   below). Repair: none here; do not count G8 before `static-vacuum-limit` is verified.
6. **nit**, `static-clauses`: say which data go into the clauses: "the clauses hold for its tower, arcs and Hamiltonians
   with $n_k$, $m_k$, $s_k=R_km_k$ and the constant $L$ of the schedule".
7. **nit**, `static-realisation`: "represents the net" should cite `local-representatives`, and the last clause should name the
   operators as `lattice-realisation` does: "stage rotations $\rho_k$ (`stage-rotation`) with $\rho_k^{R_km_kq_k}\to R(u)$ on
   $J\Hlim$". Both are in the Lean text. Add `local-representatives` to `uses`.
8. **nit**, `static-stage-hamiltonian`: $nR\ge2$, $n\ge1$ and $d\ge1$ are hypotheses in Lean and missing in the text. `uses` lacks
   `chain-letter`, `link-letter` and `stage-star-equivalence`, which the text cites.
9. **nit**, `static-bands`: $c_k$ is not introduced. Add "with $K_k$, $c_k$ the energies of the finite spin tower".

## Checked

**The clauses.** I replaced in the text of `HasLatticeClauses`, from (1) to the end, `𝓛.loc`, `𝓛.h`, `𝓛.α`, `W.size`, `W.R k * W.m k`,
`W.m`, `W.logBound`, `T.n` by the arguments of `RingTowerClauses`. Up to white space the result is the text of
`RingTowerClauses`, character for character. `hasLatticeClauses_iff` proves the same by `Iff.rfl`. `HasStaticClauses` inserts the static
model in the same places, so clause by clause it is as strong as `HasLatticeClauses`, and it adds `HasBands`. The model adds
$h_k\ge0$ at all punctures, ground energy exactly zero on the neutral ring and the norm bound $2R_k^{36}$. The model lacks
three relations of `lattice-schedule`, $d_k^{n_k}\le n_kR_k$, $c_k<n_kR_k$ and $R_k\mid R_{k+1}$. They belong to the clock, and no
clause refers to them.

**Vacuity.** (4) and (5) each begin with an existence statement for every net operator, so their product statements have
inputs. In (6) weights $f$ exist, and constant sequences and those of (5) are admissible $x_{i,k}$. In (7) the quantifier over
ground vectors is not empty: `exists_ground` and `nonneg` give one with $E_k=0$. (8) begins with the existence of the
rotations. (2) contains the equality with the net and not only an inclusion. In `HasBands` the bound off the band is not empty:
the field `tendsto_complement` with $d_k\ge1$ forces $c_k\to\infty$. The isometry of the band lives on the whole spin space, and its
errors tend to zero.

**Clause (6).** It is derived from hypotheses that `IsStaticallyRealised` really has: `HasBands` and $n_k^2\le c_k$. I compared the
hypotheses of `short-time-band.band` one by one. The compression error and $\norm{W_kT_k-\Lambda_k}\le\varepsilon_k$ come from
`HasBands`, `Λ_eq` and $\norm{T_k}\le1$. The energy $c_k$ off the encoding comes from the heat formula of the tower, the energy $c_k$ off
the band from `HasBands`, and $\eta_kc_k\ge n_k\to\infty$ from $n_k^2\le c_k$. The constants $\varepsilon$, $S$ depend on $f$ and $\rho$ only, so one
late stage serves all vectors. Both hypotheses are what the source constructs: $c_k=(2+n_k\dim S_k+\norm{DP_k})^2\ge n_k^2$ in A22.1 ⟨1⟩1,
and A21.1 ⟨1⟩2 and ⟨1⟩3 give bands with $p,q\to0$ and $G\to\infty$ by the choice of the small parameter and then of $R$, after $c_k$ is
fixed. The remark is right that A22 claims no explicit width; its review says the same (item 5). The width $1/n$ is proved upstream
only for the clock tower (L57 §4). So this clause is new, and the module says so.

**The definitions.** I read `StaticRing.lean`, `StaticVacuumModel.lean` and `RingTowerClauses.lean` against the seven texts, field by
field. Apart from the findings they agree, including the one choice of $P$, $Q$, $e$ for all punctures, the arc of the $2m_k$ sites
from $im_k$, the period $R_km_k$ and the comparison $\Lambda_k=C_kT_k$. The fields are compatible on paper: the penalty $R^{36}$ dominates the
norm of a term for large $R$, and at every puncture the states off the code lie above it by A20.2 ⟨1⟩2, so subtracting one constant
gives $h_k\ge0$ everywhere with zero attained on the neutral ring.

**Words.** "The energies come from the supplied net", "the couplings grow", "nothing selects an interaction from the category" and "no
clock, no history state" are true of the Lean definitions. $K_k$ is the energy of the finite spin tower of the net, and the
category enters only through copies of the unit and identities. Finding 4 asks for one more sentence.

**The proof.** I read all steps. ⟨1⟩2, ⟨1⟩6, ⟨1⟩7 and ⟨1⟩9 to ⟨1⟩11 I redid by hand, and they are right. The Lean theorem has the
hypotheses `NetDynamics` and `IsStaticallyRealised` and nothing else, as the interface says. I ran no build.
