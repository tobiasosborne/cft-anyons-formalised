# Review 1 of arc-lifts
Reviewer: GPT-6.2 Sol. Prover: unspecified in the interface. 2026-12-21.
Verdict: ACCEPT

## Findings

None.

## Checked

- **Statement.** W36 §1 uses a lift of length strictly below $2\pi$. L94 ⟨2⟩1 uses compactly nested arcs for the inner diamonds. `CellArc.lean` defines the turn map using $2\pi t$ and already contains the exact `radians` declaration. `ProperArc.ofTurnIoo` uses an open interval and the two strict endpoint inequalities. `ProperArc.CompactlyInside` in `CircleNet.lean` uses ambient closure. In the typed `nested` output, $b'<b<a+1<a'+1$ supplies the required length bound on the inner interval.
- **Cut chart and endpoints.** In ⟨1⟩2 the change of variable $u=t-c-1/2$ preserves the increasing orientation and gives the multiplier $-e^{2\pi i c}$. It sends the omitted Cayley point $-1$ to $e^{2\pi i c}$. In ⟨1⟩3 connectedness fills the interval and openness excludes its endpoints. In ⟨1⟩4, cutting at a point in the complementary interior leaves a neighbourhood missing the arc at both ends of the turn, so the lifted length is strictly below one.
- **Seams and compact containment.** The arc with turn endpoints $1/4,3/4$ contains chart infinity and has a single closed complement arc. A cut at turn $0$ works. The arc with endpoints $3/4,5/4$ crosses turn $1$, and a cut at $1/2$ works. Equal endpoints give the empty set and a full-turn interval leaves only a point in the complement. Both are excluded by `ProperArc`. In ⟨1⟩5 the inverse image of the ambient closure is compact in the real line, so it contains both inner endpoints while remaining inside the open outer interval. This also accounts for the exclusion of $J=I$ and of an inner interval touching an outer endpoint.
