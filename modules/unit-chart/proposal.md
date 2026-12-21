# Proposed interface for the sparse unit chart

**Open.** The literal all-spin reading of K6 with the ambient word shift is false. K2 forces the
rotation in chart coordinates to preserve every sparse prefix space. The ambient word shift can
fail to preserve even the first one. L41 defines (S_N) on the final sparse code (mathcal D).
The proposed interface uses that shift on (mathcal D) and its identity extension on
(mathcal D^perp). This gives the all-spin K6 hypothesis of `coherent-idle.rotation` and the
shift L41 uses on its idle image. If the brief requires the ambient shift on every spin vector,
that version should be rejected. The obstruction is given below.

The L14 review has a conjugation-sign slip in its “Seam, regrouping, rotation” paragraph. A constant
stored-order matrix (K) has physical-order matrix (S_N^j K S_N^{-j}). The review writes the
inverse conjugation there. Both expressions equal (K) under L14's cyclicity hypothesis. L41 (1)
has the correct sign for its position-dependent stored-order matrix.

## Split and statements

### Sparse word chart — `sparse_chart`

Let (n,Rge2), (N=nR), (V) a nonempty finite spin basis, (S=ell^2((operatorname{Option}
V)^N)), (Y_k=T_{k+2}otimes W^{otimes(N-k-2)}) for (0le k<N-1), and
(X=igcap_k Y_k=T_N). Here (T_l) spans the length-(l) sparse prefixes and
(W=ell^2(operatorname{Option}V)). Take (delta>0), (Z=1+(2N-1)delta^2), and a
self-adjoint (K') on (X). Write (J_X:Xhookrightarrow S) and (K^{
m ext}=J_XK'J_X^*).

Give each of (R,B^0,A,B^1,L,H) the payload (W), (P,D_i) the scalar payload, and (G_i)
the payload (T_{i+1}). For every word (w), including illegal words, (F_w) is the
space with orthonormal basis the assignments of payload indices to (w). For a move (e),
take (M_e=F_{e.
m src}), (alpha_e=1), and (eta_e) the target-to-source inclusion
that matches the concatenated data at the ordered pair and fixes the exterior. For a hop
take (h_e) to be the source-to-target map with that same data matching. On each (F_w),
let (kappa_w) sum ((Z/delta^2) S_N^{-j}K'S_N^j) on each (G_{N-1}) payload
at site (j-1), acting as the identity on the other payloads. A word with no final head
has a zero program block.

Then every (h_e) is a contraction, every (kappa_w) is self-adjoint, and
(|operatorname{blockDiag}kappa|le N(Z/delta^2)|K'|). There is a
`clock-path-chart` for these rows, with (F_0=M_0=G_0=mathbb C), (i_0=j_0=1),
and branch spaces (Y_k). With (p=	heta=1) and (f_0=g_0=1), the chart has the
following properties.

- K4 holds on (X). An idle code basis word has its physical data order as the chart
  coordinate at every mark, whether the marked block is blank or active.
- K5 holds with (K_{mathrm{pos},j}=K^{
m ext}) at every (j). The compression of
  (operatorname{blockDiag}kappa) to the normalised clock kernel over mark (j) has
  matrix elements (langle v',K^{
m ext}v
angle) for (v,v'in X).
- K6 holds for the actual cyclic rotation of the decorated word and
  (Sh=S_N|_Xoplus 1_{X^perp}), including the wrap. This supplies (U^R D=D S_N^R)
  on the coherent idle embedding, and then (U^R D E_0=D E_0 S_n).

Inputs by module output

- `sparse-code.spaces` and `sparse-code.embedding` give the prefix nesting, final
  intersection and shift invariance.
- `clock-words.classify` and `clock-words.moves` identify the legal paths and edges.
- `unit-clock-code.scalar` supplies K3 separately, with (sigma=sqrt 2).
  The comparison uses the midpoint ((f+g)/2), and there is only one candidate.
  K1 here follows directly from the decorated hop permutation.
- `single-offset-program.energy` supplies (K'=E_0KE_0^*+lambda(1-E_0E_0^*))
  as a self-adjoint input, with period (R) for its head conjugates. The chart statement
  takes any self-adjoint (K') on (X); the L41 specialization uses (lambda=N),
  `sparse-code.embedding` and `single-offset-program.sparse`.

Database definitions used include `sparse-word`, `sparse-prefix-space`, `word-shift`,
`clock-letter`, `clock-path-step`, `clock-path-word`, `clock-path-chart`,
`clock-move-edge`, `hop-edge` and their source, target and weight entries, `move-row`,
`block-operator`, `block-diagonal`, `clock-kernel-vector`, `tensor-product-space`,
`unitary` and `self-adjoint`.

### Neutral ring bridge — `neutral_chart_bridge`

Let (B) be the block object, (b_a:mathbf1	o B) orthonormal unit copies indexed
by the disjoint union of the payload bases of the letters. Use (Mge1) blocks and
a source (z) with unitary half-braiding and a norm-one (f:F(z)	omathbf1) spanning
(operatorname{Hom}(F(z),mathbf1)) in the trace form. In the neutral application (z)
is the centre unit. With standard solutions as in `unit-code-sector`, there is an
isometry (J) from the sum of word fibres to the ring Hilbert space, sending each
decorated word to (v_w f), where (v_w) is the corresponding word of unit copies.
Its range is the joint kernel of the commuting orthogonal unused projections (P_j).
On these basis vectors the block rotation intertwines with the decorated word rotation.
For any arc matrix (t), lift it by matrix units of the arc words and extend it by a scalar
on the arc code complement. The lift commutes with every (P_j) and acts under (J) by
(t) on the arc and the identity on its exterior, including wrapped arcs.

Inputs are `unit-code-ring.orthonormal`, `unit-code-ring.rotation`, `unit-code-ring.arc`,
`unit-code-sector.sector` and `unit-code-sector.gate`. Database definitions are
`unit-copies`, `unit-word`, `ring-hilbert-space`, `ring-operator`, `ring-rotation`,
`arc-operator`, `projection`, `tensor-power`, `trace-form`, `word-space`,
`unitary-half-braiding`, `standard-solution` and `isometry`.

Apply the bridge with (B=Y^{otimes m_N}), (M=N) and the payloads above.
The pair violation matrix is diagonal. The move square on its source and target pairs
is the square of the weighted source minus the included target, extended by zero on the
other pair types. For a restricted head this square retains the norm of the component
outside the inclusion's range. The mark count and the chemical potential are sums of single-site
and scalar terms. The pair hop and the on-site head matrices are exactly those of the chart.
The bridge therefore transports the three spin operators on the joint kernel of the (P_j).
It also leaves the complementary sector reducing. The positive unused cost (sum_j P_j)
is at least one there by `unused-sector.union). The full-ring application of the heat
and band estimates uses this extra sector estimate and the dimension bound separately.

## Doubt 14

**(a) Holds on the final code.** At mark (j), read the ungrouped data from site (j):
physical data (v) are read as (S_N^{-j}v). In these coordinates the branch inclusions
are (Y_{k+1}hookrightarrow Y_k). At the final head the compressed kernel vector has that
readout with amplitude (delta/sqrt Z). Multiplying by the head matrix in L41 (1)
and converting back gives (S_N^j(S_N^{-j}K'S_N^j)S_N^{-j}=K'). The amplitude squared
cancels the prefactor (Z/delta^2). The program is diagonal in the clock words, so
different positions have zero cross terms. Both polar comparisons use the same gaps,
the same norm bound on (B), and the compression just computed. Hopping preserves physical
data on (X), so its compression is the scalar position shift divided by (Z), including
the wrap. Full cyclicity of (K') plays no role in either step. The commutation with
(S_N^R) makes the local program periodic.

To obtain one K2 chart with these physical coordinates on (X), postcompose the
mark-relative chart at (j) by (A_j=S_N^j|_Xoplus 1_{X^perp}), including
on every branch space. Since (Xsubseteq Y_k), (A_j) preserves each (Y_k);
it also preserves the norms in every row. The cyclic rotation preserves the
mark-relative data, so it acts between the repaired charts by (A_{j+1}A_j^{-1}),
which is (Sh) even at the wrap because (S_N^N=1).

For the all-spin obstruction, in any K2 chart with scalar endpoint let (L_j)
be the idle vectors admitting a zero first branch row at mark (j). The row
formula and (delta>0) identify (L_j) with (Y_0). Physical rotation sends
(L_j) onto (L_{j+1}), since it rotates the same local prefix test. Thus K6 with
ambient (S_N) would force (S_NY_0=Y_0). Take (R=2), one active basis letter,
and the data word with active letters at (0,N-1) and blanks elsewhere.
Its first two letters are active–blank, an allowed prefix. Its right shift
starts active–active, a forbidden prefix. The corresponding ambient basis vector
belongs to (Y_0) and its shifted vector lies in (Y_0^perp).

**(b) Holds.** The mark bit changes the clock letter from (R) to (B^0) at its
site, and both letters have the same full payload (W). For a group with mark at
its first block, the first two payloads are ((v,mathrm{blank})) in (B^0 R),
and the start move puts them in the head in that order. This pair occurs at
offset zero. When the mark is elsewhere, the data still form a sparse word and
the cyclic readout starts at that mark; its prefixes are those of the corresponding
shifted sparse word. Distinct local mark states have distinct clock words, with
orthogonal copies of the active payload. The group subspace (V_{
m spin}otimes L_R)
therefore embeds with the same physical data and mark coordinates used by the idle chart.

## Proposed database entries

- `sparse-clock-payload-length` and `sparse-clock-payload` for the register count
  and finite payload basis of each letter, using sparse prefixes for (G_i).
- `sparse-clock-word-fibre` for the Euclidean space indexed by the dependent
  product of the payload bases of a clock word. This instantiates `word-space`.
- `sparse-clock-pair-map` for the pair-data matching matrix with the exterior fixed,
  in the indicated direction. Its target-to-source branch specialization is the inclusion,
  so it charges forbidden source components in the row square.
- `sparse-clock-program` for the scaled sum of final-head matrices over all
  sites of a word. The scratch definition uses the zero extension (K^{
m ext})
  and evaluates its matrix between the two shifted head basis vectors.
- `unit-word` is the tensor product of chosen unit inclusions in word order, with unitors
  as in the `unit-code-ring` interface. It is still pending in the database. The scratch
  declaration is `ucUnitWord`.
- `unit-copies` is already registered. Its scratch declaration is `ucIsUnitCopies` while
  the library declaration is pending.
