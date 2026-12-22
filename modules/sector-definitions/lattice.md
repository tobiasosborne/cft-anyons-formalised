# L68 on the lattice: what is there, what is missing
Upstream read at `9e443a77` (paths `research/…`). Library paths are relative to `lean/CftAnyons/`. Marks: **[read]** seen in the source or the Lean
statement; **[proved here]** argument given here, not reviewed; **[believed]** neither. Line counts for new Lean are guesses. Reviews of L7, L8, L10,
L14, L15, L42, L68 were read; those of L41, L48, L57, W18, A1 only in part.

## Summary
1. The abstract clock and limit theorems already admit several trials, phases and any puncture. The concrete layer (letters, ring Hamiltonian, group
  code, stage tower) has one trial, letters made of units, and the unit source.
2. The verified L94 Hamiltonian cannot be reused at charged sources. Its matrix on unit words is the same at every `z` (ring-clock-family.code,
  `Results/Carrier/RingClockFamily/Code.lean:353`), so where `Hom_C(Fz,1) ≠ 0` its low part is copies of the **vacuum**. L68 needs a new common
  Hamiltonian, also for the unit trial. [proved here]
3. The simple form (S) is correct and needs no probe and no facts on Z(C). It saves about a fifth of the lines, and the riskiest part. It does **not**
  cover L68 as stated (`Rep A ≅ Z(C)`), only `C = Rep A`-like cases.
4. For the general form (G) there is a better probe than L7's: weighted by dimensions, it has `σ = 1` at all sources, without finiteness or
  semisimplicity of Z(C). See 2.2.
5. No false statement found upstream.

## 1. Table
"General" means: hypotheses read in Lean admit the use in L68. Size: S < 200, M 200–500, L > 500 lines.

| Needed in L68 §§1–2 | Status | Module, and why / what changes |
|---|---|---|
| Bends, rotation `U`, `U^N = θ_z` on the source | verified | bend-unitary, ring-rotation-power.{isometry,power,source} (`Results/Fusion/RingRotation.lean:56,84,71`), any `z` |
| `θ_z` central, unitary, scalar if `End(z)=ℂ` | verified | inverse-twist-scalar.{central,unitary,scalar} (`Results/Fusion/InverseTwistScalar.lean:169,66,187`) |
| Dual half-braiding | verified | dual-half-braiding.{transpose_dagger,dual} |
| Natural families, arcs, locality | verified | natural-arc-algebra, ring-locality, stage-algebra.{mem,mono,commute,hom,norm}. `Puncture` is any unitary central object with a standard dual (`Defs/NaturalFamily.lean:29`) |
| W18 bank, insertion at `z ≠ 1` | verified | bank-embedding.{exists_unique,cut,injective}; bank-locality.vacancy (`Results/Fusion/BankLocality.lean:119`) at every puncture; insertion-isometry.postcomposition |
| Selector, hopping, polar steps, heat, evolution | verified | selector-assembly.heat (`Results/Carrier/SelectorAssembly.lean:39`), sparse-selector-limit (`…/SparseSelectorLimit.lean:271,353,431`): any finite `Q`, separate `F₀ M₀ G₀ i₀ j₀` per trial, phase `p q`, seam factor `θ` with `p z ^ n * θ = 1` (:64) |
| — its limits | caution | the source must be a trial, `z : Q` (:59), and its kernel a **line** (:60). So it says nothing at unlisted sources |
| Coherent wave and its rotation, L10 (3), (5) | verified | coherent-idle.rotation (`Results/Carrier/CoherentIdle.lean:44`), phase `p` and seam `θ` |
| Single offset, sparse words, `N²e^{-βN}` tail | verified | single-offset-program, sparse-program, sparse-code: no category in them. Apply per trial |
| Dimension bound | verified | ring-dimension-bound, any source object |
| L57 (6), width `1/n_k` | verified / adaptable | concrete-time-resolution, program-polar-step abstract. lattice-time-width neutral → `z` (M) |
| L42 §§1–2 | verified | vector-limit, observable-limit-irreducible, vector-heat-limit, tower-heat-limit, see 6 |
| Letters and payload | adaptable | `Defs/SparseClock.lean:24,31`, `Defs/ClockGate.lean:44` use `ClockLetter Unit` → `Q` (M) |
| Phase in the hopping gate | adaptable | `hoppingPair` (`Defs/ClockGate.lean:76`) has entries `-1`, `wordHamiltonian` (:117) has `p = 1` → `p_{q,N}` (S) |
| Ring Hamiltonian | missing | `Defs/RingClock.lean:129` is built from copies `1 → B` → letters `Fq → B` (L). Risk: words with several marks |
| Word matrices on the ring | missing | ring-clock-* (≈2,400 lines) moves only units → words with values `Hom(Fz, O(w))` (L). Hardest |
| Chart at a listed source | missing | unit-clock-code.chart (`Results/Carrier/UnitClockCode.lean:150`) is for `Unit` → `Q`, seam `θ_z` (L) |
| Lower bound at all punctures | missing | all-puncture-lower-bound.code (`Results/Limits/AllPunctureBound.lean:31`) needs one scalar matrix `t` on unit words. False form for charged letters → 2.4 (M+M) |
| Mark wave | adaptable | `Defs/MarkWave.lean:26` uniform, no trial → `p_{q,N}^j`, trial (S) |
| Group code, `C_{z,k}` | adaptable | `Defs/GroupCode.lean:32` maps into the neutral ring → ring at `z`, idle letters `Fq` (M) |
| Rotation (1) | missing | follows from coherent-idle.rotation once `U` on one-mark words is known (M) |
| Child map (3), gates, `V_z C = C L` (4) | adaptable | pair-unitary, group-pair-step, group-gate-lift, refinement-step: units → objects, see 3 (L) |
| Schedule | adaptable | neutral-ring-schedule: more letters, charged copies in `Y^m` (S–M) |
| Tower at `z`, onto the full matrix algebra | adaptable | lattice-stage-tower, lattice-vector-tower neutral. bank-embedding.neutral_surjective (`Results/Fusion/BankEmbedding.lean:511`) → block at simple `z` (M), see 6 |
| Weighted probe, wrapped transition, central kernel | missing, (G) only | 2.2 (L). Hardest in (G) |
| Finitely many simples of Z(C), semisimplicity | not in library | no result found by search. Not needed, see 2.2, 2.4 |

## 2. Selector at charged punctures
### 2.1 Smallest theorem [read, L7 §§1–3; L10; L14 (2); L15]
Let `Q` be a finite list of pairwise non-isomorphic simple unitary `q=(b_q,e^q)` in Z(C), `z ∈ Q` the actual source, letters `B⁰_q, B¹_q, P_q ↦ b_q`,
`A_q ↦ b_q⊗c̄`, `H_q ↦ c`, all others `1`, embedded orthogonally in `Y^{⊗m}`. With `F₀(q)=G₀(q)=Hom_C(Fz,b_q)`, `M₀(q)=Hom_C(Fz,b_q c̄ c)` and `i, j`
from L7 (1), suppose `ker[i,-j]={(f,f)}`, `f ∈ Hom_Z(z,q)`, and `σ`-coercivity on the complement. Then at source `z` the heat of the common
Hamiltonian is `D_z e^{-βK_z} D_z†+o(1)` in trace norm.

The probe `c` tests whether `f` passes a `c`-line drawn round the hole. The kernel is `Hom_Z(z,q)`, so `dim = δ_{zq}` by Schur in the centre. The gap
is the verified `Λ = min(1, δ²σ²/(8(1+σ)²(n+m)²))` (selector-assembly.heat).

| Fact on Z(C) | In the library? | Avoidable? |
|---|---|---|
| Finitely many simples | no | yes, weighted probe 2.2 and bound 2.4 |
| Semisimplicity | no (only for C, orthogonal-decomposition) | yes, same |
| Schur for simple objects | needs `End=ℂ`; the dagger version is elementary | no in (G), yes in (S) |
| Dual half-braidings | yes, dual-half-braiding | used by the ring anyway |
| Generating probe | no; representatives of the simples of C exist (induced-half-braiding) | in (S), yes |
### 2.2 A better probe for (G) [proved here; numerics and Lean below]
Take `c=⊕_s s` over representatives of the simples of C, with cups weighted by dimension: `ρ=Σ_s (√d_s/D) R_s`, `ρ̄=Σ_s (√d_s/D) R̄_s`, `D²=Σ d_s²`.
Both are unit vectors. Put `i(f)=(1⊗ρ)f` and `j(g)=L^z_c((e^q_c⊗1)(1⊗ρ̄)g)`. Expanding as in L7 (2), `i†j = P` with `P(g)=Σ_s (d_s/D²)
ptr_{s̄}[X_{s̄}(g)]`, `X_u(g)=(e^q_u)^{-1}(1_u⊗g)e^z_u`.
- `P(g)` is central: carry a `t`-line past it, decompose `t⊗s̄` in an orthonormal basis, bend, and use completeness. The weights `d_s` make the bent
  bases orthonormal (handle slide).
- `P(g)=g` for central `g`, as `Σ d_s²/D²=1`. Also `‖P‖ ≤ ‖i‖‖j‖=1`. So `P` is the orthogonal projection onto `Hom_Z(z,q)`.
- Hence `‖if-jg‖² = ‖(1-P)f‖²+‖(1-P)g‖²+‖P(f-g)‖²`, the kernel is `f=g=Pf`, and hypothesis `hi` (SelectorAssembly.lean:57) holds with **σ = 1**, for
  every `z`, simple or not, and every `q`.

Checks. The last bullet is proved in Lean from `i†j=P` ([LatticeProbe.lean](LatticeProbe.lean), standard axioms only). `P=P²=P*`, `tr P=δ_{zq}` and
squared singular values `{0,1,2}` hold numerically to `10⁻¹⁵` for the 8 simple objects of Z(Rep S₃), on all pairs with `Hom_C(Fz,Fq)≠0` (crossing data
of the upstream test). The handle slide itself is not formalised. This replaces "least singular value over the finitely many simple z, q" in L7 §3.
### 2.3 Can the probe be dropped?
- **In general, no.** Without it every test lies in a proper arc or reads only `Fz`. In the toric code `F1=Fe` and `θ_1=θ_e=1`, so at source `1` the
  trial `e` also has a full kernel and low hopping energy, and the low part contains `H_{X_e}` too. [proved here]
- **Marks only for listed punctures: yes.** At an unlisted simple source the kernel is `Hom_Z(z,q)=0` for each trial, so all energies are at least a
  constant times `s^{18}`. The list may be any finite set containing the unit. [proved here]
- **Leaving unlisted punctures out of the lower bound: only with care.** The represented heat of stage `k` on `G_z` sees sectors `w ⊂ z⊗Ē` (W18 item
  2), and vacuum-scaling-limit.exists asks for `‖e^{-t h_k}‖` in the whole algebra (`hbound`, `Results/Limits/VacuumScalingLimit.lean:87`). One could
  restrict to the fusion subcategory generated by the list and `D`, but 2.4 is simpler.
### 2.4 Lower bound at every puncture, without semisimplicity [proved here]
Let `w` be any unitary puncture, `E_q=ker[i_q,-j_q]` there, of any dimension.
1. Words with an unused letter cost `≥ s^{54}·1`, as today.
2. Mark number ≠ 1: hopping `≥ n^{-2}` for arbitrary spaces `F_w` and contractions (selector-hopping.form_ge,
  `Results/Carrier/SelectorHopping.lean:275`), hence after scaling a positive bound.
3. One mark, on the selector kernel `⊕_q E_q⊗ℂ^N⊗S`: the hopping compresses to `2-Z^{-1}(W+W†)` with `W` the shift times `p_q`, and `θ_w` acting on
  `E_q` at the seam. `W` is unitary for *any* unitary `θ_w`, so hopping `- b ≥ 0`, `b=2(1-Z^{-1})`. The program compresses to `1⊗K'_q ≥ 0` at every
  position.
4. Off this kernel the selector gives `Γ ≥ c s^{48}`; the cross terms are `β₁=O(s^{20})`. Thus `H ≥ -O(s^{-8})`.

Needed in Lean: selector-path.kernel (`Results/Carrier/SelectorPath.lean:697`) for a kernel with multiplicity and no distinguished `z : Q`. The
argument serves (S) and (G) alike.
### 2.5 The simple form (S): the conjecture is true [proved here, from the verified abstract theorem]
*Hypotheses.* Finite list `z_s`, unit included, `Fz_s` simple and pairwise non-isomorphic in C; `Y^{⊗m}` contains enough copies of `1` and one of each
needed `Fz_s`; `p_s^N θ_{z_s}=1`. All paths have trivial probe, `i₀=j₀=1`.
- *Unlisted trial at a listed source.* `F₀(t)=Hom_C(Fz_s,Fz_t)=δ_{st}ℂ`: `hz`, `hq` hold, and `σ=√2` (`f'=g'=(f+g)/2`). `θ_{z_s}` is a scalar because
  `Fz_s` is simple. No Schur in the centre is used.
- *No mark.* `Hom_C(Fz_s,1)=0` for `s≠1`; for `s=1` the space is there and form_ge lifts it.
- *Two or more marks.* `Fz_s ⊂ Fz_t⊗Fz_u` is possible (fusion). These words exist, with multiplicity, but only the norm bound on the moves is needed;
  form_ge lifts them. Illegal words cost at least one.
- *Unlisted puncture `w`.* `E_t=Hom_C(Fw,Fz_t)` may be nonzero. If `θ_w≠θ_{z_t}` on it, hopping costs `~ s^{20}φ²/N²`, `φ=arg(θ_w/θ_{z_t})`. If they
  agree, `w` carries **spurious copies** `E_t⊗H_{X_t}` at low energy. Nothing goes below `-O(s^{-8})` by 2.4. So the uniform bound survives, but the
  low part at unlisted punctures says nothing about sectors.
- *Attempts to break it.* Equal forgets with equal twist (toric `1`, `e`) break it, and the hypothesis excludes them. Refinement (3)–(4) and rotation
  (1) use only idle letters, so no probe enters.

*Slightly stronger, (S⁺).* Mark letters may be any `b_s` with `dim Hom_C(Fz_s,b_s)=1` and, for `t≠s`, `Hom_C(Fz_s,b_t)=0` or `θ_{z_s}≠θ_{z_t}`. The
twist alternative needs a weaker `hq` in the abstract theorem.

*Scope.* With `C=Rep A` modular and `z_X=X⊠1` this covers every completely rational net on rings over its own sector category. With `Rep A ≅ Z(C)`, as
in L68 §1 and the north star, `Fz_X` is generally neither simple nor distinct (toric code), so (S) is a **different theorem**, not a special case of
the same wording. The advisor should decide whether it is wanted.
### 2.6 (S) against (G)
| | (S) | (G) on top |
|---|---|---|
| Modules, lines (guess) | ≈ 20, ≈ 8,200 | + 5–6, ≈ +1,950 |
| Extra content | – | projection `P`, isometries `i,j`, letters `b_q⊗c̄` and `c`, chart with the wrapped transition |
| Main risk | ring words with several marks, seam | wrapped transition and handle slide |

So (S) saves about 19 % of (G). **(G) can be added later without redoing work if** from the start (a) the letter objects and the row morphisms are
parameters, (b) the sweep path is kept in (S) although redundant, (c) the lower bound 2.4 is stated for general `i₀, j₀` and kernels with
multiplicity, (d) the listed objects are central objects, not objects of C. Then rotation, group code, gates, towers and limits are unchanged, because
they touch only idle letters. Otherwise the ring Hamiltonian and its chart (≈1,800 lines) are redone.

## 3. The mark letter in the refinement
- **Replacement for unit-isotypic-unitary** (`Results/Carrier/UnitIsotypicUnitary.lean:92`) and pair-unitary (`Results/Fusion/PairUnitary.lean:87`):
  if `v_b, w_b : A_b → X` are two finite families of isometries with orthogonal ranges, there is a unitary `U` of `X` with `v_b ≫ U = w_b`. Proof: the
  two complements have equal `dim Hom(s,·)` for each simple `s`, hence are unitarily isomorphic in C. [proved here] The present extra clause (identity
  on non-unit simples) is lost and must not be used downstream.
- **Is complement matching justified for `Fq`?** Yes, also for non-simple `Fq`. It uses semisimplicity of C only, and **no** multiplicity condition of
  the site. Multiplicity (L68 §1: a power containing every simple, unbounded units) is used only to embed the letters in `Y^{⊗m}`, `m=O(log N)`.
  `UnitSite` (`Defs/UnitSite.lean:51`) states only unit copies, so the charged copies need a new hypothesis; for `D=I(X)` with `X` the sum of all
  simples, `Y` itself contains every simple (L48 §1).
- **group-pair-step** (`Results/Fusion/GroupPairStep.lean:201`): same shape, with (3) including `p_{q,N'}^u`. Phase check: `p_N^j p_{N'}^u =
  p_{N'}^{dj+u}` as `p_{N'}^d=p_N`. [proved here]
- **lattice-vector-tower** (`Results/Fusion/LatticeVectorTower.lean:66`): one `G` for all sources, evaluated at `z`; the statement at one `z` is as
  now.
- **W18 insertion at `z≠1`**: ready (bank-locality.vacancy).
- **New lemma**: on words with one charged letter, `U` moves the letter, with `θ_z` when it crosses the cut; gates fixing the mark position have no
  phase, also through the seam (L68 review, "Rotation and embedding").

## 4. Where the twist enters
`θ_z` enters twice: in `p_{z,N}^N θ_z=1` (ground line of the hopping), and in rotation (1), where also the value `t_X` matters.
Suppose `p^Nθ_z=1` but `θ_z≠e^{2πi t_X}`. Write `p=e^{-2πi t'/N}` with `e^{2πi t'}=θ_z`. Then [proved here] `U^R Λ = Λ e^{2πi(D_X - t_X + t')/n}`.

| Clause | Survives? |
|---|---|
| Heat (2), vector tower (4), irreducibility | yes |
| Interval algebras (5), represented real time (L57) | yes, both only see the spins |
| Rotations | up to the scalar `e^{2πi u(t'-t_X)}`: same adjoint action, wrong lift |
| Bare full turn | is `θ_z` always, not the net's `e^{2πi t_X}` |

If instead `p^Nθ_z≠1`, the low part at `z` moves up by `~ s^{20}φ²/N²` and the heat clause fails. The matching of twists is thus needed only for the
rotation clause. It can be a separate hypothesis of that clause.

## 5. The mark
- **Two representations, one puncture.** In (G) and (S) the kernel at `z` becomes two-dimensional and `hq` fails. The heat at `z` is that of
  `H_{X₁}⊕H_{X₂}` inside one irreducible `G_z`. The clause "the low part at `z` is the sector `X`" fails. In (5), `P` must be replaced by the two
  projections, since stage operators mix the trials. [proved here for the heat; believed for (5)]
- **A puncture without a representation.** In (G) all its energies are `≥ c s^{18}`, represented heats tend to 0, nothing else changes. In (S) it may
  carry spurious copies (2.5). The unit must be on the list, or there is no vacuum. [proved here]

## 6. The limit part
- *Arbitrary designated component* [read]: vector-limit, observable-limit-irreducible, vector-heat-limit, tower-heat-limit, bare-rotation-limit,
  represented-agreement, program-polar-step, concrete-time-resolution. No puncture appears in them.
- *Tied to the vacuum* [read]: vacuum-scaling-limit, scaling-limit-products, reducing-products, scaling-limit-vacuum take `NetDynamics A.vacuum Rot
  X`, which demands a unique fixed vector (`Defs/NetDynamics.lean:26`). A charged sector does not satisfy it with the unshifted `D_X`. The same proofs
  should run with a positive trace-class heat instead. [believed]
- `IsVacuumScalingLimit.compress` (`Defs/VacuumScalingLimit.lean:42`), `J†𝓜(I)J = A(I)`, comes from Haag duality on the vacuum space. L68 (5) claims
  only the **reducing** version `𝓜(I) ∩ {P}'`, jointly in all sectors. So a new sector structure without `compress` is needed.
- Irreducibility at `z` needs the stage algebra to act onto all operators of `K_z`. For `End_Z(z)=ℂ`: `T_{z'}(f)=Σ_α x(f v_α) v_α†`, over an
  orthonormal basis `v_α` of `Hom_Z(z,z')`, extends any `x` to a natural family. [proved here]
- A simple ground state is used only for ground-vector-limit, vacuum-gns, scaling-limit-vacuum, that is, only in the vacuum. This agrees with L68 §2.

## 7. Gaps, doubts, misprints upstream
**No false statement and no gap that needs a new idea.** Three remarks:
1. L68 §1, end: "The lower bound is uniform on the full families by finiteness of the list." The full family includes punctures that are not simple.
  This is fine by semisimplicity of Z(C), which is not cited there; 2.4 avoids it.
2. L7 §3 after (6): the constant uses finitely many simple `z, q` of the centre. Correct, but an input that Lean lacks; 2.2 avoids it.
3. L14 §3: `D_n = max_z d_z d_Y^{nm}` bounds simple punctures only. Enough for the heat, which is claimed only there.

## 8. Modules (guess)
| # | Module | Depends on | Lines |
|---|---|---|---|
| 1 | object-copies-unitary: complement matching for objects | – | 150 |
| 2 | object-words: isometries, orthogonality, append, regroup | 1 | 500 |
| 3 | one-mark-rotation: `U` and arc operators on one charged letter, seam `θ_z` | 2 | 450 |
| 4 | charged-letters: alphabet over `Q`, site hypothesis, schedule | 2 | 350 |
| 5 | charged-code-sector: code and unused part at every `z` | 2, 4 | 450 |
| 6, 7 | charged-clock-ring: Hamiltonian and its transport to word space | 4, 5 | 900 |
| 8, 9 | charged-chart: chart at a listed source, trivial probe | 3, 6, 7 | 900 |
| 10 | kernel-multiplicity-bound: 2.4, abstract | – | 400 |
| 11 | charged-lower-bound: every puncture, natural family | 6, 7, 10 | 500 |
| 12 | charged-word-limit: heat (2), evolution at a listed `z` | 8, 9 | 400 |
| 13 | charged-group-code: phased wave, `C_{z,k}`, rotation (1) | 3, 4 | 500 |
| 14 | charged-pair-step: (3) and spin gates with marks | 1, 13 | 600 |
| 15 | charged-refinement: one `G` for all sources, (4) | 14 | 400 |
| 16 | charged-spin-lift | 13 | 200 |
| 17 | charged-stage-tower: block onto at simple `z`, tower | 15 | 550 |
| 18 | charged-heat-tower: heat, evolution, representatives | 11, 12, 16, 17 | 300 |
| 19 | charged-time-width | 12, 18 | 250 |
| 20 | sector-scaling-limit: structure without `compress`, per sector | 18 | 400 |
| | **Sum (S)** | | **≈ 8,200** |
| G1 | centre-averaging: `P` of 2.2 is the projection onto `Hom_Z(z,q)` | dual-half-braiding | 450 |
| G2 | weighted-probe: `i, j`, the bend through the seam, L7 (2) | G1, 3 | 400 |
| G3 | probe-letters and generating site | 4 | 150 |
| G4 | probe-chart, with the wrapped transition | G2, G3, 8, 9 | 700 |
| G5 | centre Schur, `hz`, `hq`, multiplicity kernel | G1 | 250 |
| | **Sum (G)** | | **≈ 10,150** |

The joint interval algebra (5) and the finite spins of L63 are not in this count. Start with 1, 2, 3 and 10: they settle the risk of (S) and do not
depend on the choice between (S) and (G). G1 can be tested early and alone.
