# Review 1 of selector-assembly
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date 2026-12-18.
Verdict: ACCEPT

## Findings
1. **nit**, interface: the input `program-compression.l14_form` is declared but no step cites it.
   That is expected, because K5 enters as the hypothesis `hκ`. The orchestrator can drop the input
   or say that it is there for the downstream unit code.
2. **nit**, step <1>5: "isometry onto ker C₁". Only `C₁P₁ = 0` and the gap on the complement are used.
   The word "onto" is true, from the iff of selector-path.kernel and the fact that C preserves H₁,
   but it does no work.
3. **nit**, step <1>7: the first sentence ("each circuit of T_θ crosses the seam once, so Wⁿ = 1")
   repeats what coherent-mark-gap.ground gives in the next sentence. `Z ≥ 1`, which
   coherent-mark-gap.gap needs, comes from <1>4 and could be cited there.

## Checked
**Statement.** I read L10 §3 (4) and L14 §3 (2) at f83bc9a. The module is their finite-n form, with the
prefactors kept general (A₁, A₂). The constants are the ones the sources name: β₁ = 4A₂ + ‖B‖ is
the "sum of the other terms", μ is "n^{2p+16}(n⁻² − b) − ‖B‖", and γ = 16A₂/(Zn²). I checked by hand
that the statement is true at t = 0. There LHS = ‖1 − DD†‖₁ = dim H − dim X, since DD† is the
projection onto the coherent idle image, and RHS = (dim H − dim X) + 2η·dim X. At X = 0 (⨅Y = 0)
we have D = 0 and K₀ = 0, the corrected trace is 0, and the bound reduces to the high-energy term
on all of H. With m = 0 the meet is S and J = id. Nothing in the argument needs n > 2. The n = 2
two-cycle of hops is handled in <1>3 and <1>6.

**Hypotheses of the inputs, named one by one.**
- reducing-sector.off: V_k = the mark-count sectors, k ∈ Fin (n+1). They are pairwise orthogonal and
  sum to H because they are unions of word summands. Invariance under K_sel comes from
  selector-sectors.marks (C), selector-sectors.count (G) and the word-diagonal B. μ on V_k, k ≠ 1:
  from C ≥ 0, selector-hopping.form_ge (which needs hp, hh, hn) and Re⟨x,Bx⟩ ≥ −‖B‖‖x‖². This is
  <1>2, and it holds for every real μ, negative included.
- reducing-sector.heat: J := L, the inclusion of H₁, with L†L = 1. T := K_sel, which is self-adjoint
  by <1>1: C ≥ 0 in the Loewner order, the diagonal of G is real with hop terms in adjoint pairs, b is
  real, and B = blockDiag κ with κ_w self-adjoint (`hκsa`). hc and hμ come from off.
  X := D₁e^{−tK_X}D₁†, and t ≥ 0 is `ht`.
- reducing-sector.intertwine: for L with hc from off, and for J = (⨅Y).subtypeL with
  K₀ = J K_X J†, which commutes with JJ†.
- low-band setting for (U₁, C₁, G₁+B₁, β₁, Γ), condition by condition:
  (1) U₁ is an isometry, by the orthonormality conjunct of selector-path.kernel.
  (2) C₁U₁ = 0, by the ← direction of the kernel iff. The kernel vectors are supported on one-mark
  words of z.
  (3) Γ(1−P₁) ≤ C₁. C₁ is self-adjoint and P₁C₁ = (C₁P₁)† = 0, so
  ⟨x,C₁x⟩ = ⟨(1−P₁)x, C₁(1−P₁)x⟩ ≥ A₁Λ‖(1−P₁)x‖² by the gap conjunct, since (1−P₁)x is orthogonal
  to every kernelVec.
  (4) G₁ + B₁ is self-adjoint.
  (5) ‖G₁+B₁‖ ≤ 4A₂ + ‖B‖, see below.
  (6) 4β₁ < Γ is a hypothesis of the statement.
- two-stage-heat.heat_bound / evolution_bound, with K₂ = X, K₁ = ℂⁿ⊗X, H = H₁, C = C₁, G = G₁,
  B = B₁ and T = C₁+G₁+B₁ = L†K_sel L:
  - hU₂: U₂v = a⊗v, with ‖a‖ = 1 from the norm √n in coherent-mark-gap.ground.
  - hG, hB: compressions of self-adjoint operators.
  - hG₀: U₁†G₁U₁ = A₂((2−b) − Z⁻¹(W+W†))⊗1 (<1>6, via hopping-compression with ‖θ‖ = 1, which
    follows from `hp z` and `hpθ`). W fixes a, and so does W†, so the value on a⊗v is
    A₂(2 − b − 2/Z) = 0.
  - hG₁: coherent-mark-gap.gap with Z ≥ 1 and Π = |a⟩⟨a|, tensored with 1_X. This gives
    γ = 16A₂/(Zn²).
  - hb: ‖B₁‖ ≤ ‖B‖.
  - hγ: 4(‖B‖ + 8β₁²/Γ) = 4β₂ < γ, the second hypothesis of the statement.
  - hκ: −κ_l ≤ K_X, from −κ_l JJ† ≤ K₀ by sandwiching:
    J†(K₀ + κ_l JJ†)J = K_X + κ_l, since J†J = 1. The converse also holds.
  - hD: ‖D₁‖ = 1 on X ≠ 0, because coherent-idle gives ‖Iv‖ = ‖v‖.
  - hζ: ζ = √(2(1−Z^{−1/2})), from coherent-idle.distance with p = p_z, since I and Ξ both lie in
    H₁.
  - The resulting ε and η are the ones in the statement.

**G on one mark and the norm bound (<1>3, <1>4).** I re-derived both. On H₁ the diagonal of G is 2.
A hop edge (w,j,q) out of a one-mark word is determined by the position and candidate of the unique
B⁰ mark. Into a one-mark word it is determined by the mark and its predecessor. So each word has
out-degree ≤ 1 and in-degree ≤ 1. Each paired term is bounded by 2|⟨x_t, h x_s⟩| ≤ ‖x_s‖² + ‖x_t‖²,
which gives G|_{H₁} ≥ 0. The upper bound 4 is selector-hopping.one_mark. Since Z ≥ 1 we have
0 ≤ b < 2, so the form of T = L†(G−b)L lies in [−b, 4−b] ⊂ [−4, 4]. The polarisation step is right:
form(x+y) − form(x−y) = 4Re⟨y,Tx⟩, and ‖x+y‖² + ‖x−y‖² = 4. I also checked it numerically: random
contractions and phases on the n = 2 two-cycle and on a 5-word hop path, 2000 trials each, gave
spectra inside [0.21, 3.79] and [0.49, 3.51].

**The passage from S to ⨅Y (<1>9, <1>13).** U₁U₂v = n^{−1/2}Σ_j p_z^j η_j⊗v = Ξv, so
program-compression.coherent gives K_X = J†(n⁻¹ΣK^pos_j)J. Then
JK_XJ† = n⁻¹Σ JJ†K^pos_j JJ† = K₀ as typed. K₀ vanishes on (ran J)^⊥ and maps into ran J, so
e^{uK₀} = e^{uK_X} ⊕ 1. This gives Tr_S e^{uK₀} = Tr_X e^{uK_X} + (dim S − dim X) for every u ∈ ℂ,
and J†e^{uK₀}J = e^{uK_X}, hence De^{−tK₀}D† = LD₁e^{−tK_X}D₁†L†.

**Final dimension count.** The final count is
(dim H₁ − dim X)e^{−tλ₁} + (dim H − dim H₁)e^{−tμ} ≤ (dim H − dim X)e^{−t·min(λ₁,μ)}.
Both differences are nonnegative, because D₁ and L are isometries, and t ≥ 0. This holds for μ of
either sign, because min ≤ μ.

**Evolution.** The evolution difference is L(e^{−itT₁}D₁ − D₁e^{−itK_X})J†. This uses intertwining for
L, and for J the adjoint of the identity at z = it, since K_X and K₀ are self-adjoint.

**Script** (numpy, random instances with dim S = 5, dim X = 2, n = 3):
- K₀ = JK_XJ† holds to machine precision.
- Tr_X e^{uK_X} = Tr_S e^{uK₀} − (dim S − dim X) holds at u = −0.7, 0.3 and 2.0.
- With κ_l = −λ_min(K_X), the bounds −κ_l JJ† ≤ K₀ and −κ_l ≤ K_X hold together.
