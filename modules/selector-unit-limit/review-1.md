# Review 1 of selector-unit-limit
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date 2026-12-18.
Verdict: ACCEPT

## Findings
1. **minor**, steps <1>7 and <1>13: the exponent is wrong. From <1>4 and <1>5,
   β₁/Γ ≤ 6s²⁰/(a s⁴⁸) = (6/a)s⁻²⁸. The proof writes 20 − 48 = −34. As stated, the bound
   (6/a)s⁻³⁴ does not follow from the cited bounds and fails on every instance my script tried.
   **Repair:** write s⁻²⁸ in <1>7, and (24/a)s⁻²⁸ in place of (24/a)s⁻³⁴ in the η bound of <1>13.
   Nothing else changes, because the term still tends to 0.
2. **nit**, interface notes: "β₁ and β₂ ~ s²⁰". The proof gives β₂ ≤ r s⁵ (<1>8), and L14 gives
   O(s⁶). Only β₁ is of order s²⁰. This is a note for the orchestrator. It does not affect the
   proof.
3. **nit**, <1>1: "That input also supplies the rotation". K6 plays no part in this module, so the
   sentence can go.

## Checked
**Statement.** I read L14 §3 (2)–(3) at f83bc9a, with δ = n⁻² from L14 §1. The module is (3) for the
unit-only code with a single candidate, so the sector K_z is all of H_n. The powers s⁵⁴ and s²⁰,
the value b = 2(1 − Z⁻¹), the program (Z/δ²)K_n on the final head G_{n−1}, and s_n with
log(2 + dim) all match. Our bounds are sharper than the source's: ‖B‖ ≤ 2s⁵ against O(s⁶), β₁ ≤ 6s²⁰
against O(s²¹), and errors s⁻⁸ against s⁻⁶. They are consistent with it.

**Instantiation of selector-assembly.heat (<1>1).** I matched the hypotheses one by one:
- hδ and hδ' hold since 0 < n⁻² ≤ 1.
- m = n−1 with hm := le_rfl. The assembly's Z = 1 + (n + (n−1 : ℕ))δ² equals the Z_n of the
  statement for n ≥ 1.
- hi (σ = √2), hz and hh come from unit-clock-code.scalar. hq is vacuous on Unit.
- hf₀ and hg₀ hold with f₀ = g₀ = 1. hp and hpθ hold with p = θ = 1.
- hhop is K4 of unit-clock-code.chart, whose seam factor is literally `if … then 1 else 1`.
- hκ is K5 with K^pos_j = K_n. hκsa holds because the blocks are a real scalar times K_n, or 0.
- A₁ = s⁵⁴ > 0 and A₂ = s²⁰ > 0, since s ≥ n ≥ 2.
- Y_k = ⊤, so ⨅Y = ⊤, JJ† = 1 and K₀ = n⁻¹·n·K_n = K_n. The lower bound holds with κ_l = c₀, and
  the trace correction dim S − dim ⊤ is 0.
- The operator K_sel of the assembly is the K_n of the statement, term by term.

**Removing the arbitrary chart unitaries (<1>2).** I re-derived each part.
- (a) K4 forces all V_j to be equal. Let V_j v = (c.idle j)⁻¹(1⊗v). The hop edge
  (idle_j, j, ()) exists, and its target is idle_{j+1}. Its hop map is the identity, so the
  component at idle_{j+1} is V_j v, and K4 says this is V_{j+1}v. Following finRotate around gives
  V_j = V for all j. V is unitary because the chart maps are unitary and v ↦ 1⊗v is unitary
  S ≅ ℂ⊗S.
- (b) The branch rows force V_{j,k} = V_j. Take x with x_idle = V_j v and x_{br0} = δV_{j,0}v. The
  move B⁰R → PG₁ has weight δ and identity row maps, so the row is δ(V_{j,0}v − V_j v). The chart's
  row is δ(1⊗v) − δ(1⊗v) = 0. Since δ > 0, V_{j,0} = V_j. The moves G_iR → D_iG_{i+1} have
  weight 1, and they give V_{j,k+1} = V_{j,k}. At n = 2 only the first edge exists, and k = 0 is
  final. So the final branch component of η_j v is Z^{−1/2}δ V v.
- (c) K5 gives V†K_nV = K_n. Distinct kinds carry distinct mark letters, the mark position fixes j,
  and the G position fixes k. So the only κ-block that η_j meets is branch_j(n−2). This gives
  ⟨η_j v', Bη_j v⟩ = (δ²/Z)(Z/δ²)⟨Vv', K_nVv⟩ = ⟨v', K_n v⟩, so V†K_nV = K_n and VK_n = K_nV.
- (d) The comparison operator is D_n e^{−tK_n}D_n†. With p = 1, idleEmbedding = D_n∘V, so
  D = D_nV, and De^{−tK_n}D† = D_n V e^{−tK_n} V† D_n† = D_n e^{−tK_n} D_n†.

**Powers of s_n, by hand and by script.** I worked them out by hand first. Then a sympy/mpmath script
(scratchpad `powers.py`) checked them over a grid: n = 2…59, 100, 300, 1000; s/n from 1 to 10⁴;
‖K_n‖ ∈ {0, (s−n)/2, s−n}. That is 1464 cases. Results:
- Λ: the second entry is exactly 1/(4(1+√2)²n⁴(2n−1)²) ≤ 1 (sympy). So
  Γ = s⁵⁴/(4(1+√2)²n⁴(2n−1)²) ≥ a s⁴⁸ with a = 1/(16(1+√2)²), using (2n−1)² ≤ 4n² and n ≤ s.
- Z − 1 = (2n−1)/n⁴ ≤ 2n⁻³, so 1 ≤ Z ≤ 2 and b ≤ 4n⁻³.
- ‖B‖ ≤ Z n⁴ ‖K‖ ≤ 2s⁵.
- β₁ ≤ 6s²⁰.
- γ ≥ 8s¹⁸.
- β₁²/Γ ≤ (36/a)s⁻⁸.
- β₂ ≤ (2 + 288/a)s⁵.
- β₂²/γ ≤ (r²/8)s⁻⁸.
- β₂/γ ≤ (r/8)s⁻¹³.
- √(2(1−Z^{−1/2})) ≤ √2 n^{−3/2}.
- ε ≤ (288/a + r²)s⁻⁸.
- η ≤ (24/a)s⁻²⁸ + (r/2)s⁻¹³ + √2 n^{−3/2}.
- μ ≥ s¹⁸/4 for n ≥ 8. The threshold is right: 4n⁻³ ≤ n⁻²/2 ⇔ n ≥ 8, and s ≥ 8 gives s¹³ ≥ 8.
- λ_n ≥ s¹⁸/4 on the tail where 4β₁ < Γ and 4β₂ < γ.

All of these held in every case. The only failure is finding 1, β₁/Γ ≤ (6/a)s⁻³⁴, which failed in
all 1464 cases. The corrected (6/a)s⁻²⁸ held in all of them. In the worst case ‖K‖ = s − n, both
tail conditions already hold at n = 2, and μ > 0 from n = 4.

**Dimension term.** dim H_n ≤ e^{s_n} − 2, so dim H_n · e^{−tλ_n} ≤ e^{s − ts¹⁸/4} ≤ e^{−s} once
s¹⁷ ≥ 8/t. The factor dim H − dim S lies in [0, dim H].

**"Eventually".** The QED applies the assembly only on a common tail. That tail is n ≥ 2 and n ≥ 8,
together with the tail of <1>11 where 4β₁ < Γ and 4β₂ < γ, the tail of <1>15, and the tail where
ε ≤ 1. On it both upper bounds are below half the tolerance. This is correct for Tendsto atTop.

**Trace term.** Re Tr e^{−(t/2)K_n} is ≥ 0 and bounded uniformly in n by `htr` at t/2 > 0. The
prefactor uses the fixed c₀ and tends to 0 because ε_n and η_n do.
