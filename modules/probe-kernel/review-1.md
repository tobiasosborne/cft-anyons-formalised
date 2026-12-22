# Review 1 of probe-kernel

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). 2026-12-22.

Verdict: ACCEPT

## Findings

None.

## Checked

- The module uses the equality equivalence of `centre-averaging.test`, with unitary half-braidings, standard source and probe pairings, and the dimension-weighted probe hypothesis all supplied. It gives the diagonal central-morphism kernel of L7 (3) for these probes. Specializing to `q = z` uses the same unitarity hypothesis in both slots. On distinct listed punctures, `IsTwistMatching.disjoint s t hst` supplies exactly `hzq`, in the direction from the source to the trial. On a diagonal puncture `simple s` and `ne_zero s` supply exactly `hs` and `h₀`. The unitary half-braidings and the source pairing are carried by the punctures.
- `spherical-trace.positive` gives a positive real value $n$ on the nonzero identity. With $s=n^{-1/2}$, the factor in the squared norm is $\bar s s=s^2$, since the first argument of the trace form is conjugate linear. The start and return maps are linear, so they agree on the normalized identity because they agree on the underlying identity of the centre object. Every diagonal solution is $f=g=t\,\mathrm{id}_a$, hence $f=(t/s)f_0$. Conversely, the common image condition holds on all multiples of $f_0$ by linearity.
- If the identity of the underlying source vanishes, then every map out of the source is zero, so a vector of squared norm one is impossible. The scalar endomorphism condition alone still holds in this case. This checks the need for `h₀` in `line`, while `empty` follows from the vanishing of the underlying central morphism and applies also when a zero object occurs.
