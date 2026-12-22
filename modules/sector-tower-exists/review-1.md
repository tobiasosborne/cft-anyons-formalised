# Review 1 of sector-tower-exists

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **minor**, steps <1>1 and <1>3. Explicitly record that the chosen $m$ is the number of reference cuts of $D$. Cite `cut-count` for $N_k=2^km$ in <1>3 and add that definition to the interface. This makes the cut labels in the comparison unambiguous.
2. **minor**, `prose.tex`, Data. Replace “$V_s$ trivial off the first cell” with the intertwining identity $V_s\pi_{s,I}(a)=aV_s$ on every proper arc disjoint from the open first reference cell. Here $V_s$ identifies two Hilbert spaces.
3. **nit**, M12. Add the docstring called for in `briefs/l68.md` §2.3. For each fixed $\ell<1$, one code and one tower serve the whole list and cover all arcs strictly shorter than $\ell$. The witnesses may depend on $\ell$.
4. **nit**, final remark. The asymptotic for $m$ holds for the least qualifying even $m$ as $\ell$ tends to one. The proof permits any even $m\ge18$ with $m>13/(1-\ell)$.

## Checked

The TOML type matches M12 and the TOML statement matches the Lamport statement. They assume the same separable vacuum space, net properties, vacuum heat and finite family of covariant sectors. They give the depth and width bounds, bin counts, penalties, projection commutation, basis embedding, common lift compression, the two types of operator-norm limits and both exterior comparisons. The code $C$ and tower $F$ are shared by all sectors. The dependent codes and spin encodings vary with $s$, and the embedding maps vary with $k$ and are shared by the vacuum and the sectors. The natural-number indices in the Lean basis equation cover the common cyclic bin set because $F.n=C.n$ and every bin count is positive. Both comparisons use the same fixed $\ell$. This is the net-side assertion in `briefs/l68.md` §§2.3 and 10.4 required for the joint algebra argument in L68 §3.

An even $m\ge18$ with $m>13/(1-\ell)$ exists for every $\ell<1$. The vacuum input supplies $D.m=D.q=m$ and the uniformly spaced cuts. Spatial split and Haag duality give irreducibility, while strong additivity and rotation covariance give inner continuity. Each sector supplies data $E_s$ over this same $D$, the positive spin phase for the rotation identity, and exactly the isometry and arc intertwining conditions used in the comparison. The sector hypothesis supplies local normality and scalar commutant for the code input. That input returns the same $b$, $g_k$, $B_k$ and code spaces for the vacuum and all sectors. In the comparison take $n=C.n$, $g=g_k$ stagewise and the spaces $C.\mathcal D_k$ with the instances carried by $C$. The small basis index $J:\mathrm{Type}$ returned by the code input instantiates the comparison's universe-polymorphic $J$. Both signatures use `CutLetter (Fin (cutCount D.m k)) (g k) J` for the alphabet, with bin index `ZMod (C.n k)`. Grid positivity and $64D.q\,4^k\mid C.n(k)g_k$ are returned at every stage. The vacuum and sector cut code identities identify the comparison encodings with the chosen code encodings.

For <1>5, precompose the support function in both arguments with the letter map on the bins in $Y$. Injectivity gives the same off-$Y$ agreement test, and the basis identity gives the same matrix elements. The same contractions $O_k$ on the same spaces retain their norms, eventual exterior cell arcs and weak matrix-element limits. Each old intertwiner $W$ thus gives the same vectors $W\xi$ in the new spanning set, so density passes. The spin input is applied to those very codes and its implication is then instantiated for each $s$ at the fixed $\ell$. An empty sector index leaves the vacuum construction in place, and $\ell\le0$ makes both comparison conditions vacuous by the strict arc-length test.
