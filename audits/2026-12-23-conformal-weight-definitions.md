# The covering group, Möbius covariant sectors and the conformal weight (G11)

Reader: Claude Opus 5.6, 2026-12-23, without the author's context.
Read: `scratch/law/G11/plan.md`, `scratch/law/G11/Statements.lean`, `db/definitions/mobius-sectors.toml`, the entries and Lean files below them, and the interfaces named in the task.
Literature, in the PDFs of `refs/`: Guido and Longo (GL), Kawahigashi, Longo and Müger (KLM), D'Antoni, Fredenhagen and Köster (DFK), Weiner (W).

## Verdict: ACCEPT WITH CHANGES

**No blocker, no major.** Every theorem in `Statements.lean` is true as stated, and no Lean statement has to change. Five minor findings and four nits.
Two of the minors concern Lean code (names that the database check will refuse, and two definitions that are now in the library). The other three concern texts.

Nothing here is proved in the library yet. What I checked in Lean is listed at the end.

## Findings

### Minor

**1. Three public definitions have no database entry.** `turnVector`, `mobiusCover.toMobius` and `mobiusCover.rotMatrix` are public `def`s that `db/definitions/` does not name, so `db.py check` will report an error once they are in `lean/CftAnyons/Defs/`.
`toMobius` also deserves an entry: the text of `mobius-sector` uses it as ḡ. The topology is an instance, so the check does not ask for it, but it is half of the definition and `lean_form` does not show it.

*Repair.* Write the vector and the matrix out inside `mobiusCover` and `rot`. Append the topology instance to the `lean_form` of `mobius-cover`. Add the entry:
```
id = "mobius-cover-projection"
term = "projection of the covering group"
statement = '''The projection of the covering group \dref{mobius-cover} to $\NetMobius$ \dref{net-mobius-group} is the homomorphism that sends $(g,f)$ to the class of $g$.'''
lean = "CftAnyons.mobiusCover.toMobius"
uses = ["mobius-cover", "net-mobius-group"]
```
`mobius-sector` should then cite `\dref{mobius-cover-projection}`.

**2. `cover-trace-class-heat` does not mean Tr e^{-tL₀} < ∞ for a general V.** The definition sees eigenvectors only.
- *Example.* Let V be the direct integral of the lowest weight representations of weight h over h in [1, 2]. A weight vector for a lives on the h with a − h in ℕ, a null set, so every weight space is zero. The condition holds, with sum 0, but e^{-tL₀} is not even compact.
- For irreducible sectors there is no problem: the full turn is a scalar, so the rotations are diagonal. All uses in the plan are of this kind, so the Lean form can stay.
- "trace-class-rotation-heat is the same for a representation of the Möbius group" also needs a condition. That entry sums over n ≥ 0 only, this one over all real a. They agree if the rotation energy is positive.

*Replace the notes by:*
> For a sector (mobius-sector) this is Tr e^{-tL₀} < ∞ for every t > 0: the full turn is a scalar, so the weight spaces span K, and only the a = h + n with n = 0, 1, 2, … contribute. For a general V it is a condition on the eigenvectors of the rotations only: a direct integral of lowest weight representations over an interval of weights has no weight vectors and satisfies it, although e^{-tL₀} is not trace class. For a representation that descends to the Möbius group and has positive rotation energy it is trace-class-rotation-heat.

The docstring of `HasTraceClassHeat` needs "for a sector" too.

**3. The notes of `mobius-sector` do not say what the literature says.**
- GL do not only "ask covariance": positive energy is part of their definition of a covariant representation (§2.1, p. 6). Proposition 2.14, p. 13, derives it from covariance and finite statistics.
- The existence of V is known for more than "the sectors of a completely rational net". DFK, Theorem 5, p. 7, has it for every locally normal representation of a diffeomorphism covariant net, and W, Theorem 3.8, p. 18, adds positive energy. The nets of the last theorem are diffeomorphism covariant, so on paper these two conditions exclude no sector there.
- Without diffeomorphism covariance there are sectors with no V at all (W, p. 3; DFK, p. 2).

*Replace the last two sentences of the notes by:*
> Guido and Longo, arXiv:hep-th/9505059v1, §2.1, p. 6, define a covariant representation in this way, with the universal covering group and positive energy, and call its unitary equivalence class a sector; here the pair (π, V) itself is meant. By their Proposition 2.14, p. 13, positive energy follows from covariance if the statistics is finite. For a diffeomorphism covariant net every locally normal representation has such a V (D'Antoni, Fredenhagen and Köster, arXiv:math-ph/0312017v1, Theorem 5, p. 7) with positive energy (Weiner, arXiv:math-ph/0507066v1, Theorem 3.8, p. 18); for a completely rational net see also Kawahigashi, Longo and Müger, arXiv:math/9903104v2, Corollary 40, p. 27. Without diffeomorphism covariance V need not exist (Weiner, p. 3). These are remarks. V is supplied, and no proof uses its existence.

**4. The notes of `mobius-cover` prove less in Lean than they suggest, and more on paper than they claim.** "A connected covering group" is not proved in Lean either, only surjectivity and the kernel. The missing fact is easy on paper, so the name is right (answer 1).

*Replace "The space of the pairs is … nothing uses it." by:*
> In Lean: the projection is a continuous surjective homomorphism whose kernel is the rotations by whole turns (mobius-cover.covering). Not in Lean, and used nowhere: it is a covering map, and the group is simply connected. On paper: the matrix of rot(-f(0))(g,f) has the rows (1/r, 0) and (c, r) with r > 0, and (g,f) ↦ (f(0), r, c) is a homeomorphism onto ℝ × (0,∞) × ℝ.

The docstring of `mobiusCover` says "the universal covering group" with no such remark. Add "that it is simply connected is not proved here".

**5. `Statements.lean` no longer elaborates.** `CircleNet.HasFiniteIndexPair` and `LocalMobiusNet.IsCompletelyRational` arrived in the library today (`Defs/CompletelyRationalMobiusNet.lean`), so the copies at the top are declared twice. *Repair:* delete the block "From G1, in the merge queue". The rest elaborates.

### Nits

- **6. `phase` is narrower than the plan.** The plan says "any one-parameter group U that implements the rotations". The Lean statement asks for a whole covariant sector, with a heat of finite trace. Additivity, continuity and covariance of U are enough for the first clause, and U(1) = e^{2πis} for the second. Weaken the hypotheses, or write "the rotations of any covariant sector with this π" in the interface. One may also claim ∃! c.
- **7.** `CircleDeg1Lift.one_apply'` is not needed. Delete it.
- **8.** `mobiusCover.isTopologicalGroup` is more useful as an instance.
- **9.** `conformal-weight`, notes: add "L₀ is the generator of V on the rotations, without the constant −c/24".

## Answers

### 1. The covering group: yes

- **Action.** With the column v(t) = (sin πt, cos πt) the point is sin/cos = tan πt, the turn point of t. So t = 0 is 0 and t = 1/2 is ∞.
- **Rotation.** The matrix with rows (cos πx, sin πx), (−sin πx, cos πx) sends v(t) to v(t + x), with r = 1. It is the matrix of `mobiusRot (2πx)`, and of R(2πx) in GL (B.1).
- **Period.** v(t + 1) = −v(t), so f(t + 1) = f(t) + 1 is consistent, and r > 0 ties the sign of g to f.
- **Kernel.** If g = 1, then f(t) − t is an even integer, constant by continuity. If g = −1, it is odd. So the kernel is {((−1)ⁿ, t + n)} = {rot n}, infinite cyclic.
- **Topology.** f is determined by g and f(0), so the pairs are the closed set {(g, y) : g v(0) in ℝ₊v(y)} of SL(2,ℝ) × ℝ with the subspace topology. This is the pull-back of the covering ℝ → rays. By the homeomorphism of finding 4 it is simply connected. `CircleDeg1Lift` has no topology in Mathlib, so there is no second instance.

### 2. `IsMobiusSector`: the notion of the literature

- **It is GL's covariant representation**, irreducible, with strong continuity and equivalence to the vacuum on every arc written out. The covariance formula is their (2.1).
- **The eigenvector form is enough.** V(rot 1) commutes with all π_I(a), so it is e^{2πis}. Then x ↦ e^{-2πisx}V(rot x) is a continuous representation of the circle, and K is the sum of weight spaces with weights in s + ℤ. So "no weight below 0" is L₀ ≥ 0.
- **Redundant, all harmless.** Equivalence on arcs (type III, separable, on paper). Continuity of V, as soon as one continuous V exists, because uniqueness does not use it. For diffeomorphism covariant nets also positive energy (finding 3).
- **Nothing missing, no conflict.** The vacuum satisfies all fields (in Lean, given the continuity of the projection).
- **Nothing excluded.** V(rot 1) may be any scalar: e^{2πi/16} for h = 1/16, of infinite order for irrational h, as in the charged sectors of the U(1) current.

### 3. The theorems: all true

| Statement | Argument |
|---|---|
| basic facts | Rotations by the addition theorems; `rot` is continuous in both coordinates; (g, f, t) ↦ f(t) is jointly continuous by lifting, which gives the topological group |
| covering, central | Answer 1; every g in SL(2,ℝ) has a lift. rot n = ((−1)ⁿ, t + n), and f(t + n) = f(t) + n |
| generated | g = k a k' in SL(2,ℝ) with a positive diagonal. The product of the lifts differs from (g, f) by some rot 2n |
| perfect | Let N be the commutator subgroup, d(s) the lifted dilation. d(s) fixes ±1/2, so rot(1/2) d(s) rot(−1/2) = d(−s); hence d(s)² is in N, and so is d(s) = d(s/2)². d(s)n(t)d(−s) = n(eˢt) for lifted unipotents, so all of them are in N. For \|x\| < 1/2, rot x = n₊(tan(πx/2)) n₋(−sin πx) n₊(tan(πx/2)), also for the lifts: 0 goes to x/2, then to the turn of tan(πx/2)/cos πx, then to x. So all rotations are in N |
| class, unique | T(g) = V'(g)* W V(g) W* commutes with the irreducible π', so it is a scalar χ(g). χ is a character of a perfect group, so it is 1. **No continuity and no positivity is used.** W carries weight spaces to weight spaces |
| phase | V(rot x)* U(x) is a scalar, and a continuous character of ℝ: e^{2πicx}. At x = 1: e^{2πis} = e^{2πic}e^{2πih}, so s = h + c + n. The sign of c is right |
| exists | Answer 2: K ≠ 0 is a sum of weight spaces, with weights in (s + ℤ) ∩ [0, ∞). This set is discrete, closed and bounded below, so **the least weight is attained** |
| turn | A weight vector for h gives e^{2πis} = e^{2πih}. Another weight a has e^{2πia} = e^{2πih} and a ≥ h, so a = h + n with n in ℕ. That every n occurs is not claimed |
| heat | X = e^{-a} on the weight space of a. 0 ≤ X ≤ 1 since a ≥ 0; injective; Tr Xᵗ = Σ d(a)e^{-ta}; X commutes with V(rot x); the full turn is e^{2πih}; `stripUnitary X (2πx)` is e^{2πixa} on the weight space of a. The first clause alone fixes X, since the weight spaces span K |
| vacuum | A weight a needs e^{2πia} = 1, so a is an integer, and positive rotation energy gives a ≥ 0. Ω has weight 0. Heat: the weight spaces for n in ℕ are the old ones, all others are zero |
| odd | V(g, f) is Γ(u(g)) on the odd part, with u of `spinor-mobius`. Clause (c) there makes (u(g), Γ(u(g))) an admissible pair in `hU` for the class of g, **so covariance holds for every g of the cover**, first on the products c(f)c(f'), then on A(I) by normality. rot x acts on b_S by e^{2πix Σ_S(n+1/2)}, \|S\| odd, so the least weight is **exactly 1/2**, at S = {0}. The heat is part of ∏(1 + e^{-t(n+1/2)}) |
| last theorem | `conformal-net-sectors.main` with the data of `heat`; derived in Lean from these two |

Further points asked for:

- **vacuum, hypothesis.** Irreducibility is right: it is literally the fourth field. For a local Möbius-covariant net it is equivalent to a unique vacuum (GL, Proposition 1.2), but the library does not have this step for every such net.
- **odd, `hU`.** The hypothesis is not void: `majorana-even-net.net` provides it. The choice r = −u(g) is also admissible and gives the same operator on the even part.
- **last theorem, universes.** H and all K_i lie in `Type w`, ι in its own universe, as in `SectorData`. D' and the solution come before the net and the universes are no restriction.
- **last theorem, instances.** The three instance families on K are ordinary binders, and `SectorData` picks them up. The pairing P of the theorem is the one in `SectorsRealised`, as in `conformal-net-sectors`.
- **last theorem, spin 0.** `o.elim 0 h` is the spin of `SectorData.vacuum`, and it is the conformal weight of the vacuum by `vacuum`.
- **last theorem, "∃ X".** This hides no choice: the first clause determines every X_i.

### 4. The gap is closed

Before, one sector could be moved to any spin by a character. Now V is unique for π, so h_i and the energies are invariants of the sector, and the shifted vacuum is no longer an example.

**What a physicist may say, once the modules are verified:** Take a completely rational, Haag dual local conformal net with trace-class heat, and finitely many irreducible Möbius covariant positive-energy sectors with finite characters and conformal weights h_i. Put them at different simple objects of Z(𝒞), not the unit, with twists e^{2πih_i}. Then for every ℓ < 1 one sequence of lattice models has as its limit the vacuum and all these sectors, each with its own L₀, whose lowest value in the sector i is h_i.

**What must still not be used:** "The conformal weights are derived from 𝒞, or predicted by the lattice." The h_i enter through the supplied representations, and the twist fixes them only modulo 1.

Also not to be used:
- "ζ_i is the anyon of the sector i". Only the twists agree. Two sectors whose weights differ by an integer can be exchanged, and the vacuum may also sit at a boson that is not the unit. That the twist is the statistics phase is `conformal-spin-statistics`, a candidate.
- "The lattice models are Möbius covariant in the limit". Only the rotations and L₀ are recovered. Dilations and translations are not in the conclusion.
- Everything on the list of `uniform-inverse-sectors`, except that "Möbius covariant sectors" and "conformal weights" may now be said of the **hypotheses**.

These sentences belong in the notes of `mobius-sectors-realised`.

### 5. The database entries

| Entry | Text and Lean form | Notes |
|---|---|---|
| mobius-cover | agree; the instance is missing in `lean_form` (1) | finding 4 |
| mobius-cover-rotation | agree | none |
| mobius-cover-dilation | agree | none |
| cover-weight-space | agree | right |
| mobius-sector | agree, field by field | finding 3 |
| conformal-weight | agree | right; nit 9 |
| cover-trace-class-heat | agree | finding 2 |

The plan's remark on the literature is right. KLM's "conformal" means Möbius covariant with positive energy and cyclic vacuum (p. 10).

## Checked in Lean

Files in `scratch/reader-g11/`, not tracked.

- `Basic.lean`, no `sorry` used: `toMobius_rot`, `continuous_rot`, rot 1 ≠ 1, the lift part of `commute_rot_int`, and `vacuum` without its clause on the heat, from the continuity of the projection as a hypothesis.
- `Uniq2.lean`: the first clause of `class`, from `isPerfect` as the only unproved input. Only covariance, irreducibility of π' and K' ≠ 0 are used.
- `Last.lean`: the last theorem from `conformal-net-sectors.main` and `heat`, both as unproved inputs.

Everything else in answer 3 is a paper argument. The product formula for small rotations I also checked numerically, for matrices and lifts.

## Not checked

The proofs of the inputs, `SectorsRealised` below its definition, and the published versions of the four papers. I read the arXiv versions in `refs/`; no web search was needed.
