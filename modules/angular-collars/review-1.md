# Review 1 of angular-collars
Reviewer: Claude Opus 5.6. Prover: GPT-6.2 Sol design worker, revised by the orchestrator (as stated in the notes of the interface). 2026-12-22.
Verdict: ACCEPT
## Findings
1. **minor**, interface, type of `support`: `pairs.map Prod.snd` does not elaborate. The declaration lives in
   `CategoryTheory.Center`, where `Prod.snd` resolves to the functor `CategoryTheory.Prod.snd`. Write
   `(pairs.map (fun p ↦ p.2)).prod` (the form already used for the layers) or `_root_.Prod.snd`. With this change alone
   the whole type elaborates against the verified files. Fix it before the interface is locked.
2. **minor**, step <1>4: "move the disjoint gates to the right" is awkward for `List.prod`. An induction on the list from the
   right avoids the partition. For X = P A P*, with P the product of a tail of the layer, prove together
   (a) X lies in the algebra of the extended run, and (b) every element that commutes with A and with all gates of that tail
   commutes with X. (Such an element also commutes with the adjoints, since the gates are unitary.) For the next gate W:
   if W misses the current window, it commutes with A by `commute` and with the tail by the disjoint runs, so
   W X W* = X by (b); if W meets the window, it lies in the extended algebra by step 3 and `mono`. A gate of size 0 is in
   the first case, and `natural-arc-algebra.gate` is not needed at all.
3. **minor**, steps <1>1, <1>3, <1>5: the starts are casts of a possibly negative integer, of a natural number, or of
   `g.1.val`. Prove one private lemma first: for i : ℤ, x ∈ cyclicArc M m (i : ZMod M) iff there is y : ℤ with
   (y : ZMod M) = x and i ≤ y < i + m. Step 3, the dichotomy for pairs, disjointness of the microscopic runs and the final
   inclusion are then statements about integer intervals and floor division by s. There is no such lemma in the library.
4. **minor**, step <1>3 and the notes: every gate that occurs satisfies 2 · size ≤ m. Indeed a layer gives depth ≥ 1, so
   d ≥ width − 1 ≥ size − 1, and 2k + 2d < m with k ≥ 1. So a gate never covers the ring and no separate case is needed.
5. **nit**, step <1>5: "For the last layer re ≤ d" should read "after all layers r is the number of layers, r ≤ depth, so re ≤ d".
6. **nit**, prose statement: say that a run has at most 2n children, or that the gate algebra is given. The type says it through
   `∃ h : s * size + (M - s * size) = M`. It is implied by finding 4, so nothing is lost.
7. **nit**, inputs: `exists_unique` only explains what ι is, and `gate` is only an analogy. Lean needs neither.
## Checked
**The statement against the source.** It is L41 §4 with W18 items 5 and 7 and general depth and width. The allowance is
d/(2n) turns per end, with d = 16 · 13 = 208 for the source constants, which is the 104/n of the upstream review; the
source writes the weaker 16 · 14/(2n). Rounding and the sum over stages are not claimed here.

**The type, by elaboration.** After the repair of finding 1 the type compiles (Lean run in a scratch file, with `sorry` as proof).
- Mask: n blocks of t letters `true` and 2s − t letters `false`. Its length is 2sn = M and its count of `true` is nt = N, so
  hM, hN and hK can hold together. K = 0 when t = 2s is allowed.
- Characterisation of ι: the hypothesis is accepted as it stands by the verified
  `bankEmbedding_mem_arcSubalgebra`, so it is the same cut-zero equation, and `exists_unique` supplies exactly one ι.
- Order: `BinCircuit.op` is `(layers.map (fun L ↦ (L.map op).prod)).reverse.prod ∘L pairOp`. G has the same form, with the
  pair product rightmost. G is unitary under the hypotheses (proved in the scratch file).
- Casts: t·j in ZMod N, 2s·p and s·start.val in ZMod M, and s(2j − d) in ZMod M are independent of the lift, as N = nt and M = 2ns.
- Natural subtraction: M − L, M − 2s, N − tk and M − s·size occur only next to a proof of a + (M − a) = M. The only other one
  is width − 1. For width 0 it gives d = 0, and all gates are scalars, so this is right.

**Consistency and use.** The hypotheses hold for example with n = 4, k = 1, depth 1, width 2 and all gates 1. With the source
constants they need n > k + 208, which a doubling ring reaches. A `BinGate` of size g ≥ 1 is lifted to a unitary in the algebra of
its s·g sites, and one of size 0 is a phase and lies in the scalars. Pair unitaries use start 2s·p for the children 2p and 2p + 1, as in
`BinCircuit`. At early stages a circuit may contain gates with size > m, for which no such lift exists. The properness hypothesis
fails there, so the consumer has to define G at those stages in some other way, and `support` says nothing about them.
The iteration is literal: with t' = s, n' = 2n, k' = 2k + 2d, j' = 2j − d the output membership is, by `h` alone, the input
membership of the next stage (compiled), once N' = n't' is identified with M = ms.

**Edge cases.** n = 1: properness and k > 0 contradict each other, so the statement is empty. Depth 0 or no layers: d = 0 or unused
allowance, covered by steps 2 and 5. Width 0 and size 0: above. Oversized gates: finding 4. Seam: all starts are cyclic, and step 1
cuts after the window, so the window is a suffix also when it crosses the seam. Repeated pairs: each conjugation preserves the
window algebra separately. A gate of positive size cannot be repeated in a layer; a scalar can, harmlessly.

**The proof.** All steps re-derived. Step 1: with b = (j + k) mod n the word is unchanged by the rotation by 2sb, the last k blocks have
length 2sk and count tk < N, and the starts 2s(b + n − k) and t(b + n − k) are 2sj and tj in their rings. Steps 2 to 5 as written;
the targets of `mono` are proper (2sk < M, and each intermediate run is at most the final one).
The combinatorial claims (starts and counts of step 1, the dichotomy for pairs, the growth by width − 1 per layer in step 3, the
final inclusion) were also tested by computer: all cases of step 1 with n ≤ 5, s ≤ 3 and |j| ≤ 2n, and random layers with n ≤ 9,
s ≤ 3, width ≤ 5, depth ≤ 3, including width 0, size 0 and runs through the seam. No failure.
