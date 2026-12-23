# Review of majorana-implementers
Module: majorana-implementers. Commit of the reviewed text: d742ce1c (worktree diffeo).
Reviewer: Claude Opus 5.6 (high). Date: 2026-12-23.
Review of the additions of 2026-12-23 only: the last clause and steps 1.17, 1.18.
Verdict: ACCEPT

## Findings
None.

## Checked
- Old parts. The two old conclusions and steps 1.1 to 1.16 are unchanged. The new conjunct speaks of the same U, inside the same existential. The input type of `spinor-diffeos.exists` is the new one, with clause (f).
- Statement. The Lean type says the words, including "for every set S" and the direction: r maps the space of S into that of mS, and U(g) belongs to m with gp = mp. That r is unitary is proved but not exported. The clause of `majorana-even-net` that uses this one does not ask for it.
- 1.17. gS = mS as sets, and a complex-linear isometry of h onto h is a unitary, so clause (a) carries over.
- 1.18. `shale-stinespring.unique` allows any real-linear c_2 and any map R. With c_2 = c, U = W, V = W_g it gives W_g = zW, the side that is needed. The phase z is on the right side in jU(g) = zWj.
- Inputs. `fock-representation-rules.unitary` and the two definitions of the Möbius group and action are declared.
