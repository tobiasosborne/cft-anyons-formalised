# Review 1 of static-uniform-inverse
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 2d76f896, static-vacuum-limit at bf814470, sources at ef53f4f.
Verdict: ACCEPT, with finding 1 repaired before the module is locked

The Lean type is right and the proof is complete. One sentence of the words is false. It does not touch the type or the proof and its repair is one line, so it is a minor. But it stands in the statement of a headline
theorem, so it must not be locked as it is.
The theorem is not proved yet: static-vacuum-limit, static-site-hamiltonian and modules below it are open at this commit.

## Findings
1. **minor**, statement (interface and `lamport.tex`) and the notes of `static-clauses` in the database: "Every local term contains all of the supplied energy $K_k$ of its stage" is **false** for the model.
   There are $n_kR_k$ terms, one for each block. By `chain-site-matrix` and `chain-bond-matrix` the matrices $P_\alpha,Q_\alpha$, which carry the ring of links of $K_k$, occur only for the block $i=0$ of a group ($P_\alpha$ and the squares) and for
   $i=R_k-1$ ($Q_\alpha$ on the spin of the next group). For $0<i<R_k-1$ the term is the penalty, twice the occupation, the hopping with amplitude $-1$, and the share of the subtracted ground energy, a scalar. The source says so:
   "The internal hopping is independent of every spin" (A20, Idea). So for $R_k\ge3$, which the construction always has, $n_k(R_k-2)$ of the $n_kR_k$ terms contain nothing of $K_k$ but a scalar.
   The sentence is true of the ring of links, before the chain is put in. It comes from finding 4 of the review of static-clauses, which carried it over to the terms of the ring of sites.
   Repair, in all three places: "In every group of $R_k$ blocks the terms at the two ends together contain all coefficients of the supplied energy $K_k$ of the stage, which may act on all spins of the ring at once. The other terms
   contain only a penalty, a hopping and a constant." The advisor approved the old words and should be told.
2. **nit**, statement: "The number $R_k$ has no upper bound" can be read as a claim that $R_k$ is unbounded. Repair: "The theorem gives no upper bound for $R_k$".
3. **nit**, statement: the clock theorem says in its statement "The identification of the sectors with $Z(\cat)$ is not part of the statement". Here this is only in the notes of the module. The north star speaks of these sectors,
   so the sentence should stand in the statement here too.
4. **nit**, statement: "at most a constant times $1+\log(n_kR_k)$" does not say what the constant may depend on. In the type it is one number for all $k$, chosen after the net. Repair: "a constant that does not depend on $k$".
5. **nit**, step <1>4: it cites <2>1, which is inside the proof of <1>2 and out of scope. Repair: cite `circle-net-consequences.inner` again.

## Checked
**The type.** I compared it with `uniform-inverse-completely-rational.clauses` token by token. It differs in two tokens, `HasLatticeClauses` → `HasStaticClauses`, once in the chiral and once in the full case. The quantifiers, the hypotheses on the
net, the choice of $D'$ and the solution before all nets, and the formula for the double cones are the same.

**HasStaticClauses against HasLatticeClauses.** The text of the clauses (1) to (8) in `RingTowerClauses` is that of `HasLatticeClauses` after renaming (compared by script), and `hasLatticeClauses_iff` is `Iff.rfl`. `HasStaticClauses` puts
the static model in the same places, with $n_k$ groups of $R_km_k$ sites and the constant of the schedule. No clause is lost or weaker. Different are:
- more: $n_0\ge2$, $n_k^2\le c_k$, the low bands, $h_k\ge0$ at all punctures, ground energy exactly zero on the neutral ring, the bound $2R_k^{36}$;
- less: $d_k^{n_k}\le n_kR_k$, $c_k<n_kR_k$ and $R_k\mid R_{k+1}$ of the clock schedule, which no clause mentions;
- less explicit: $\tau_k$, the matrices $P,Q$ and the constant are only said to exist, with the sum of the $P,Q$ products fixed as the ring of links of $K_k$ at $\tau_k$. The words claim no more. They rightly do not repeat "the
  coefficients are computed from the supplied energy" of the clock theorem.

**The words, sentence by sentence.**
- "The energies come from the supplied net": true, $K_k$ is the energy of a finite spin tower of $A$, $R$, $X$.
- "The couplings grow", "nothing selects an interaction from the category": true. The terms contain copies of the unit and identities only, and $u$ and $\cat$ are arbitrary.
- "Every local term contains all of the supplied energy": false, finding 1. I also transcribed the two matrices and changed $P,Q$ at random: for $R=2,3,5$ only the blocks $0$ and $R-1$ of a group change.
- "The terms have norms up to $2R_k^{36}$": true, it is the field `terms`. The bound is honest in size. The penalty alone has norm $R_k^{36}$, since in every block some letter is not allowed, and the rest is at most
  $2\kappa R_k^{32}+\abs c\le4\kappa R_k^{32}\le R_k^{36}$ (static-site-hamiltonian <1>3, <1>5, <1>6).
- "A term acts on $2m_k$ neighbouring sites": true, the field `terms`. The bound on $m_k$ is a field of the schedule.
- "Nothing is said on the locality of the dynamics", "only the site and its dual are chosen before the net": true.

**The proof.** Every hypothesis of every cited output is at hand:
- <1>1 is the output `site`, in which no net occurs.
- <2>1: `rational` needs only the hypothesis of <1>2, `of_dynamics` the heat, `inner` strong additivity and rotation covariance.
- <2>2: the spatial split needs separability, covariance, additivity, Haag duality and split. The rigidity is the direction from charge cancellation of `iff`. The code needs the projectively continuous implementers, a field of the rational net.
- <2>3 needs the heat and the code, for the same $R$ and $X$.
- The QED of <1>2 needs the central pairing of <1>1, heat, covariance, Haag duality, inner continuity and the tower, exactly the hypotheses of `static-vacuum-limit.main`. `static-clauses.main` needs the heat and the realisation.
- <1>3 is <1>2 for $x\mapsto A.U$ of the rotation by $2\pi x$. The hypothesis on the dynamics is not used, and the text says so.
- <1>4: `cylinder-generation.closed` for $V(s)=\Ug Xs$ gives the formula in the form of the type.

**Not empty.** The hypotheses are those of the clock theorem, so the example of the module majorana-completely-rational serves here too in the chiral case.

The references of both texts are inputs, and the types of the inputs are those of the cited outputs (compared by script). I ran no Lean.
