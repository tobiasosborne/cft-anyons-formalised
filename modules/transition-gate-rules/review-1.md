# Review 1 of transition-gate-rules

Reviewer: Claude Opus 5.6 (high), without the prover's context. Lamport proof and interface, status `draft`.

**Verdict: ACCEPT.** No blocker, no major, no minor.

## Findings

1. **nit**, ⟨1⟩4⟨2⟩1 and ⟨2⟩3. Injectivity of t ↦ TurnPt(t) on [-1/8,7/8) and "the rotation by x turns takes TurnArc(-1/8,1/8) to
   TurnArc(x-1/8,x+1/8)" come from the entry circle-turn-point (NetRot(2πs) sends TurnPt(t) to TurnPt(t+s)). Cite it there.
2. **nit**, ⟨1⟩4⟨2⟩1. "Take c = 1" uses that A(I) is a von Neumann algebra, so contains 1. Cite \dref{circle-net}, already an input.
3. **nit**, ⟨1⟩9. The rest of the list moves first, then the first factor: G_u u^n = g_u(rest_u u^n) = g_u u^n rest = u^n g rest.
   The text gives the two moves in the other order.
4. **nit**, `notes` of module.toml. "spatial split with b = 1" is c = 1 in the proof.

## Statements against Lean types

All eight agree, hypotheses included.
- `absorb_family` controls only the algebra of the arc of length 1/4 around x. It does not say what S_x does to other algebras, and
  the words do not suggest more. It is not vacuous relative to its hypotheses. Taking u = 1 gives S_{x+1} = S_x, as it must.
- `continuous` needs the net only through R, not the split; that S and S' exist is a hypothesis there, met by `absorb_family`.
- H = 0 is excluded for nets by the unit vacuum and harmless elsewhere. n = 0 or 1 leaves no pair p_i ≠ q_i, so ι is empty and the
  product is 1. The empty list gives 1 in all three `products_*` outputs.

## Own derivation

- `compose`, `chart`, `covariant`: direct from V'V*, with no phase.
- `absorb_family`: closures [-1/8,1/8] and [1/4,1/2] are disjoint modulo 1. With S_x = R_2(x)S_0R(-x),
  S_{x+u}R(u) = R_2(u)R_2(x)S_0R(-x) = R_2(u)S_x. For a = R(x)bR(x)*, S_x a S_x* = R_2(x)(b⊗1)R_2(x)* = a⊗1.
  The direction of the rotation agrees with circle-net-rotations.
- `continuous`: the hypothesis at x = 0 gives S_x = R_2(x)S_0R(-x), and the adjoint is R(x)S_0*R_2(-x). ⟨1⟩5 with
  T_{(x,x')} = S'_{x'} and v_{(x,x')} = S_x*z gives joint continuity, not only separate continuity: the bound
  ‖T_s v_s - T_t v_t‖ ≤ ‖v_s - v_t‖ + ‖(T_s - T_t)v_t‖ has a fixed vector in the last term.
- `products_continuous`: gates have norm at most one, so normality of PairPlace on the unit ball suffices; X may be any space.
- `products_covariant`: pair_power applies with a = u, T the gate of G_u and T' the gate of G, in this order.

## Definitions

transition-gate agrees with its Lean form, z ↦ V'(V*z). circle-net-spatial-split gives more than needed (both factors); only c = 1 is
used. circle-net-rotations: vacuum invariance and R(1) = 1 are not used. Nothing to change.
