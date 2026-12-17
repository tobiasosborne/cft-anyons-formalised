# Brief for provers (levels 1 and 2)

Run `python3 scripts/db.py show ID`. It prints the interface, every definition and the statements of
all inputs. Read the source notes the interface lists, in `~/Projects/cft-anyons`, read-only. They
are raw material: re-derive every step. Do not trust a step because a review accepted it.

You own `modules/ID/prose.tex` and `modules/ID/lamport.tex` and nothing else. Scratch goes to
`scratch/ID/`. Write the files early and extend them, so partial work survives.

## Format

`prose.tex` is a complete proof in plain mathematical prose, as a good textbook would print it.

`lamport.tex`:

```
\modulehead{ID}{Title}
\begin{statement}
Every output by name, with all hypotheses and constants explicit, exactly as in the interface.
\end{statement}
\begin{proof}
\step{1}{1} Claim. \pf Justification naming steps, \mref{..}, \dref{..}, \tref{..}.
\step{2}{1} Sub-claim, where a step is not immediate. \pf ...
\qedstep{1} \pf ...
\end{proof}
\begin{remark} Optional: what is not proved. \end{remark}
```

Each step states a claim that is true or false on its own, with its quantifiers. The justification
names what it uses. "Clearly", "similarly" and "by a standard argument" are not justifications.
Cover the edge cases: zero, empty, one-dimensional, equal indices. Choose the decomposition that
Lean will want, since every step should be a plausible `have`.

Use only macros of `tex/macros.tex` and only the declared inputs. If you need another symbol,
definition, truth or module, put it under "Proposed database entries" in your reply.

## Finish

`python3 scripts/db.py check` shows no error for your module other than a stale derived file, and
`scripts/tex.sh ID` succeeds. If the statement is false or a step fails, say exactly where in the
file and stop. That is a good outcome. A confident wrong proof is the worst one.

Reply in at most ten lines: what is proved, any deviation from the interface or the source, gaps,
proposed database entries. Do not commit.
