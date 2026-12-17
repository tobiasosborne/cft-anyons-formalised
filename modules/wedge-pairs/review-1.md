# Review 1 of wedge-pairs

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **minor**, last sentence of the statement (interface and Lamport) and step <1>5. It says "Hence in W42, for every coarse $\Phi$" without the condition of the source, that each filled pair occupies two adjacent physical slots in this order. The interface notes leave that to the layout module. Write "Hence in W42, if the layout places the coarse slots in increasing order and each filled pair in adjacent slots in this order". Step <1>5 should name the same two conditions, since the increasing coarse wedge is the wedge over $J$ in the order of $L$ only under the first.
2. **minor**, same sentence. $\Delta$ is not in the database and is not introduced here. Say "where $\Delta$ is the wedge of the filled slots in increasing order", or mark the sentence as a remark outside the output. The interface type does not contain it.
3. **nit**, interface type. `M` is the module in the type and $E$ in the statement, and its instances are not listed. `[Fintype L]` is not needed, since `J` and `Y` are finsets.

## Checked

- *Any commutative ring.* Step <1>1 derives $rs=-sr$ from $(r+s)^2=0$ and the vanishing of the squares, without dividing by 2. Moving a vector past a pair uses that relation twice, and the two signs cancel. It holds in characteristic 2 and for modules that are not free. The truth `mathlib-exterior-square-zero` is blessed and gives what is used.
- *Sorting.* Initially every inversion is a singleton before a pair. An adjacent swap removes one inversion and keeps the order within each kind, so only such swaps occur and the process ends.
- *Flattening.* If the least label $z$ of a later unit exceeds $y_{2l}$, adjacency excludes $y_{2l}<z<y_{2l+1}$ and disjointness excludes $z=y_{2l+1}$, so $z>y_{2l+1}$. This is the only use of adjacency.
- *Degenerate cases.* $D=0$, $J=\emptyset$ and $J\cup Y=L$ hold. Equal or zero vectors $v_z$ do no harm, because the argument is about labels.
- *Enumeration* (a diagnostic, not a proof). For $|L|\le8$, every $Y$ made of adjacent pairs and every $J$ (1681 cases), the number of inversions between $J$ and $Y$ is even.
- *Source.* Generalises W42 item 5 and its proof at `277bbb3`.
