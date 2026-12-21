ACCEPT WITH CHANGES

## Findings

- **A — Correct the energy normalization in the registry.** The `net-dynamics` statement identifies the source's
  nonnegative, vacuum-zero $D$ with $L_0+\bar L_0-c/12$. L40 §1 assumes an abstract vacuum-zero generator. L94 §1
  uses the rotation Hamiltonian in the chiral case and the vacuum-normalized cylinder-time generator in the full
  case. A Casimir-shifted Hamiltonian with vacuum energy $-c/12$ requires subtraction of that vacuum energy before
  taking the heat. Keep the Lean contract `(hX : NetDynamics A.vacuum R X)`, including `apply_vacuum : X Ω = Ω`,
  and state simply $X=e^{-D}$, $D=-\log X$, with cylinder-time implementation a separate full-case hypothesis.
- **B — Prove the basic bin API before using it.** Provide the supported-operator rules below, product
  compression, shift unitarity, child indexing and halving, and `(C.op)† ∘L C.op = 1`. The latter is a theorem of
  the current definition. It supplies the linear isometry needed by `StageTower.V` and the norm bound in
  `finite-code-comparison.bound`.
- **B — Record the extra input to L57 §4 at assembly.** For a schedule `N : ℕ → ℕ` and `F : FiniteSpinTower A R
  X`, impose both `∀ k, ‖F.K k‖ < (N k : ℝ)` and `∀ k, F.c k < (N k : ℝ)` (ruling 8). The first can follow from
  the second via the energy bounds, while the converse fails for a surjective code. L41 also chooses nested block
  multiples with $N\ge\max(2n,d^n)$. The fixed-temperature limit does not give the literal $c_0 n_k^2$ gap in L57 (6). The example below with penalty $n_k^{3/2}$ still satisfies
  every field. For the concrete-width proof, export the producer's penalty bounds or repad at assembly. Write
  $Q=TT^*$, $B=T^*KT$, and use $K'=QKQ+c'(1-Q)$, $c'=(2+nd+\|B\|)^2$, before choosing $N$. Then $c'\ge n^2$ and
  $\|B\|\le\sqrt{c'}$. L57 §§1–3,5 need the output comparisons, uniform energy lower bound and separable stage
  limit. Those sections give some common vanishing width. Ruling 11 leaves the explicit $1/n_k$ optional.
- **B — Keep the full rotation commutation explicit when needed.** `P k` commutes with the one-bin rotation by the
  two unitaries and `shift_comp_T`. The fields do not force commutation with every rotation at that stage. For
  example two equal-energy characters of momenta $1$ and $1+n_0$ agree on $R(1/n_0)$, so a cutoff can keep their
  sum at stage zero and the whole eigenspace afterward. Any one finite comparison error is allowed. Heat-band
  cutoffs actually commute with all rotations, by `cutoff-bands.commute`. A consumer of that stronger fact can
  take `∀ k x, (R x : H →L[ℂ] H) ∘L F.P k = F.P k ∘L (R x : H →L[ℂ] H)` separately. L41 and the bare-rotation
  limit of L42 use the one-bin relation and its powers.

**C — Derived fields and Lean design.** Finite rank of $P$ follows from $T^*T=P$. $d>0$ follows from the coded
unit vacuum. $c\ge0$ follows from $0\le K\le c1$ on the nonzero spin space. The complement bound forces $c_k\to\infty$. For heat commutation, put $Q=TT^*$.
The heat identities at $t=1,2$, $X^{(2:\mathbb R)}=X^2$, and $Q(1-Q)=0$ give $PX^2P=(PXP)^2$, hence
$((1-P)XP)^*(1-P)XP=0$ and $PX=XP$. On $\operatorname{ran}Q$, take the logarithm of the $t=1$ identity, and on $1-Q$ the energy is
$c$. This gives the real-time identity from the heat and `NetDynamics`. Conjugating the $t=1$ identity by $S$
gives shift commutation via the logarithm and $RX=XR$. Keeping both fields can save consumers from repeating
calculus proofs. With the heat identity and $K\le c1$, the coded vacuum gives $c\ge0$, and contraction of
$e^{-K}$ gives $K\ge0$ by the logarithm. Strong exhaustion plus heat commutation yields eventual vacuum inclusion.
The subtype in `lift` handles membership and `star` without proof transport between arcs.
Existential runs per $(k,a)$ suffice for L42. Universes `Type` permit concrete small word models, while `Type u`,
`Type v` would accept large existing carriers without transport. Projected instances match on a concrete
code/tower. Use local `letI` when needed. Keep data as explicit arguments, and use `Nonempty` of the data
structure for a theorem of existence. Give the long spin-space type a registered abbreviation if shared.

**C — Registry and layers.** Eight primary declarations have entries. Keep `unitBasis`, `unitCode`, `unitCircuit`,
`unitSpinBasis` and the global `NeZero (2^k)` instance private/local to examples, or register retained public
definitions. Cite `unitary` for the two interfaces and `isometry` for the tower API. Import
`trace-in-bases.basis` where its characterization is used. Put `exists_cellArc_compactlyInside` in
`cell-arc`’s API. Fix L39 §5 citations (the note ends at §4). Give
projection fields docstrings. Put basic API with the definitions under `Defs/` and geometric halving with
`CellArc`. API that requires a result module belongs in a dedicated `Results/<Strand>/` rules file named by
`rules` in the entry, with those module imports declared by its consumers.

**C — Sign and example checks.** Use $n_k=2^k$, $d_k=2$, $P_k=1$. Two levels and two letters are minimal for a
single-flip test. The constant scalar algebras form a local isotone von Neumann net on $\mathbb C^2$ with unit vacuum $e_1$. $R(x)=\mathrm{diag}(1,e^{2\pi ix})$ is strongly continuous, fixes $e_1$,
multiplies under addition, and is one at a full turn. It acts identically on the scalar algebras, establishing
covariance for `mobiusRot (2πx)`. $X=\mathrm{diag}(1,e^{-1})$ satisfies `NetDynamics` and
$\mathrm{Tr}(X^t)=1+e^{-t}$. Encode $e_1$ as all zeros and $e_2$ as $n^{-1/2}\sum_j e^{-2\pi ij/n}|j\rangle$ with
a single flip at $j$. Right shift sends $|j\rangle$ to $|j+1\rangle$ and this wave to $e^{+2\pi i/n}$ times
itself. Stage two has $n=4$ and eigenvalue $+i$, distinct from inverse shift ($-i$) and truncated division ($1$).

The parent map is $|0\rangle\mapsto|00\rangle$, $|1\rangle\mapsto(|10\rangle+e^{-2\pi i/(2n)}|01\rangle)/\sqrt2$.
The phases on $2j,2j+1$ and the factors $1/\sqrt n,1/\sqrt2$ give exactly the child wave. Use no gates. The step
error is zero. Use $K=0,1,c_k$ on the vacuum, wave and their orthogonal complement, with $c_k=(3+2n_k)^2$. This
gives both order bounds, shift commutation, heat eigenvalues $1,e^{-t},e^{-tc_k}$ and $2^{n_k}e^{-tc_k}\to0$. The
strip equation divides the symbol $s e^{-it\log s}$ by $s$ at $s=e^{-1}$, giving $e^{+it}$ (at $t=\pi/2$, $+i$).
Lift $z1$ as $z1$, supported even on the empty set. For each proper $J$ some entire cell eventually has closure in
$J$, so use that cell as the support witness. Norm, adjoint and full-output equalities hold at every stage.

For a non-scalar finite-dimensional example, take the constant diagonal algebra on two levels and trivial
rotations. Encode its basis by the all-zero and all-one words, with parent map $|b\rangle\mapsto|bb\rangle$. Use
the same two energies and penalty. Lift each diagonal at one cell compactly inside $J$, with zero before such a
cell exists. This gives the two actions exactly on the code eventually. One can even choose the vacuum
proportional to $e_1+e_2$ and the heat diagonal in the vacuum and its orthogonal direction. Such a reducible
example tests locality, while L38/L94's type III interval factors exclude finite-dimensional examples.

The scratch Lean file elaborates with proofs of support monotonicity, adjoints, scalar support,
disjoint commutation, shift unitarity and transport, child indexing and halving, the wave eigenvalue
(including $+i$ at four bins), and the strip symbol on the excited eigenvalue.

## Definition checks

**`bin-support`.** Split a word $w$ into $(u,v)$ on $A,A^c$. Its matrix is $f(u,u')\delta_{v,v'}$. For any
existing outside word $v$, compress to the closed span of words with that outside word to get a bounded $o$, with
$\|o\|\le\|O\|$. Every diagonal block is the same $o$ and off-diagonal blocks vanish, by basis density. This
proves $O=o\otimes1$ on the Hilbert tensor product for arbitrary alphabets, with no row-summability assumption on
an arbitrary matrix. The converse follows on the basis. If the outside word space is empty the full space is zero
and one can choose $o=0$. Include identity, zero, sums, scalar multiples, monotonicity, adjoints, products (same
support, or $A\cup B$ by monotonicity), disjoint commutation and product compression. The tensor description
proves the product and commutation rules by factoring the disjoint coordinates. For compression to the same
subalphabet at each bin, restrict both word indices in the matrix formula. For a general one-bin subspace use its
ONB and tensor the inclusion. This also gives strong exhaustion and shift-commutation of the resulting product
projections by finite subsets of the alphabet.

**`bin-shift`.** Reindex the Hilbert basis by $w'_i=w_{i-1}$, inverse $w'_i=w_{i+1}$. This gives a unique unitary
on the whole Hilbert space, and conjugation sends support $A$ to $\{i:i-1\in A\}=A+1$. `mobiusRot_smul_cellBin`
and `mobiusRot_smul_cellArc` in `CellArc.lean` move the spatial support by $+1$, including at the seam. The phase
check above uses the convention that the inner product is linear in its second slot.

**`bin-gate`.** `cyclicArc` gives the consecutive run including wraparound. Disjointly supported gates commute by
the disjoint-support rule, including on infinite alphabets. A zero-size run acts by a scalar phase and a run of
size at least $m$ covers the whole ring. Those edge cases are harmless. For a proper collar estimate work where
the enlarged run is proper.

**`bin-circuit`.** The children of $p$ have representatives $2p.\mathrm{val},2p.\mathrm{val}+1$ in $[0,2n)$, with inverse quotient
and remainder by two. With denominator $2n$ their half-open cells partition the parent half-open cell exactly,
including the last parent. The open parent arc is the interior of the union of half-open cells, so the midpoint is
retained. The `pairOp` matrix determines it by basis density. For columns indexed by two input words the inner
product is the product of the one-parent column inner products. Each sum of absolute products converges by
Cauchy–Schwarz, so finite iterated Fubini over the parents applies even for infinite alphabets. This yields
orthonormal columns and the isometry. Parameters `depth width` belong on the generic circuit. The two interfaces
can specialize to $16,14$, or share registered constants with the collar arithmetic. No new degrees of freedom are
needed in the interfaces.

**`bin-circuit-operator`.** Reversing the list of layer products applies the layers in list order. One layer
enlarges the support of a child operator by adjoining only the gates that meet it, at most 13 child bins per end
for a run and width 14. Multiplying layers gives $104/n$ per end for 16 layers, and L41's $120/n$ allows rounding.
For the parent step, transport a supported operator on its parent factors to the corresponding child pairs,
extending it on the local orthogonal complement and tensoring identities outside. This gives an intertwining lift.
Literal $C.op\,O\,C.op^*$ can have global support. Setting $O=1$ gives the circuit range projection, and a tensor
of proper pair range projections can involve every pair. L41 §3 gives the unital embedding by vacancy insertion
and unitary extension on each pair. Its ambient observable algebra and exact intertwining are outputs of assembly. The optional divisibility $d_k\mid d_{k+1}$ in L40 §2 concerns
unital embeddings of the plain spin matrix algebras. L41 uses the carrier construction instead.

**`net-dynamics`.** L40 §1 and ruling 7 agree with the fields. `X ^ t` for `t : ℝ` is `CFC.rpow`, the unital
nonnegative-real-spectrum calculus $s\mapsto s^t$ (`CFC.rpow_def`). For $t>0$ the symbol extends continuously by
zero at spectral zero and gives $e^{-tD}$. The $t=0$ convention is the identity. No bounded negative-time heat is
required. For positive operators, the extended trace norm is the sum of nonnegative diagonal entries
(`trace-in-bases.basis`), so finiteness is trace class. Injectivity permits the spectral logarithm even when zero
is in the spectrum. The spectral bounds give $-\log X\ge0$. The fixed-space fields give $\ker(-\log X)=\ker(1-X)=\mathbb C\Omega$. Rotations commute with the spectral calculus, with no equality of generators
assumed. Keep group laws, period, strong continuity, vacuum invariance and geometric action in
`CircleNet.IsRotationCovariant`. The unit-vacuum norm is duplicated when given `A.vacuum`.

**`cyclic-vector-code`.** L39 §§1–3 gives the same separable one-bin space at each site of stage $k$, hence a
countable ONB alphabet and product word basis. It uses $n_k=32\cdot2^k$. Allowing any positive starting size
preserves every L40 use. L39 (2) gives the exact isometry and one-bin covariance, and §3 uses a pair isometry per
parent, followed by two sets of eight layers on runs of 14 child bins. L39 (4) gives operator-norm error bounded
by $2\sqrt{p_k}$, summable. L39 §4 (5) gives operator-norm full-output error $\le2\|a\|\sqrt{p_k}$ and its
adjoint. Take the buffer arc strictly between $I$ and $J$ and round it to bins, still with closure in $J$ for
large $k$. Failed checks give zero on the retained factors. Early stages may also use zero. The construction and
the review §4 give the contraction bound and the exact adjoint rule using the same checks for (a,a^*). L40 as
written uses the operator-norm estimate in `full-output-lifts.tendsto`. Pointwise input errors would suffice with
the uniform lift bound and $P_k\to1$, by replacing $P_k\xi$ with $\xi$ inside the error. No linearity,
multiplicativity, extra vacuum output or separability field for $H$ is used. The code into a countable-basis space
implies separability of $H$. The vacuum is used to construct the code upstream and to choose cutoffs through
`NetDynamics`.

**`finite-spin-tower`.** `cutoff-bands` provides the increasing, exhaustive vacuum-containing finite-rank $P_k$
and bounded generators on their ranges. `covariant-polar-code.polar` gives $T^*T=P$ and $ST=TR(1/n)$, with the
concrete spin word space charted by an ONB. L40 (3) gives the finite circuit at the same bounds. Together, (4),
`finite-code-comparison.bound` and the summable majorant give exactly the step norm in `stage-tower`. $TP=T$ and
$TT^*$ is a projection, so $\|T\|\le1$. Adjacent nesting gives nesting for all $k\le l$, and $P_k\to1$ gives
$\|T_k\xi\|\to\|\xi\|$. L41 (3) transfers the same error to $\Lambda_k=C_kT_k$ using an isometry $C_{k+1}$. L40 §4
and `spin-energy` give nonnegativity, the scalar order bound, shift commutation, the two exponential fields and
the complementary trace bound. For heat use `cutoff-bands.generator` and $T^*=PT^*$. The sign of real time is
$+itK$. The finite trace of the complement is exactly $(d^n-\operatorname{rank}P)e^{-tc}$. L42 (1) follows after
the additional lattice heat estimate. L40 (5) and `full-output-lifts.compression/tendsto` give the lift fields,
including the two adjoint limits. L41 §2 needs a lift on the **full carrier observable algebra** with bounded
algebra norm and exact action on $C_k$ for the operator and its adjoint. Once supplied, these fields give
`Local.Represents` with $C=\|a\|$, choosing zero at finitely many early stages. L42 §3 also uses collars, Haag
duality and inner continuity as separate hypotheses. L42 §2 and L57 use the uniform lower bound across carrier
components, which comes from assembly. Ruling 9’s exponential carrier dimension bound is a separate estimate.
There is no required growth bound on the spin alphabet.

## Not checked

Full upstream proof reconstruction, the analytic and categorical assembly, and a complete Lean constructor for the
plane-wave tower. The product-support and circuit-isometry arguments above are on paper.
