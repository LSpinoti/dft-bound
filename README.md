# Exact DFT with a smaller remainder

**[Luka Spinoti](https://github.com/LSpinoti)**, author of the proof of the refined DFT bound (`Race.refined` and `Race.strict`).

This proof builds on [Halit Ziya KARTAL’s v9 algorithm and original 5/2+ proof](https://github.com/bigospeedrun/verifier/pull/367). OpenAI Codex generated the revised recurrence argument, Lean proofs and checks.

The submitted DFT bound is `loglogpow:5/2+`. The sharper explicit estimate is proved in `Race.refined`.

For a positive integer input length n, write T, L, R and S for its first four iterated natural logarithms. The work estimate is asymptotic. The correctness proof covers **every positive length**.

One exact scalar/index RAM program satisfies, for every fixed $c>5/(4\ln 2)$,

$$
W(n)=O\!\left(n\sqrt{T}\,L^{5/2}\exp(c S^2)\right).
$$

[Submission.lean](Submission.lean) contains the theorems. [PROOF.md](PROOF.md) explains the change to the recurrence.

| Lean declaration | What it certifies |
| --- | --- |
| `Race.refined` | One DFT program with the explicit estimate above |
| `Race.strict` | This estimate is little-o of the earlier v9 bound with $\exp(\sqrt R)$ |
| `Race.beatsRate` | The program's work is little-o of $n\sqrt T\exp(C\sqrt L)$ for every fixed $C>0$, including 0.0001 |
| `Race.bound` | The verifier target for `loglogpow:5/2+`, for every positive epsilon |
| `Race.refinedConvolution` | A convolution program with the same explicit estimate |

## What changed

[Halit Ziya KARTAL's v9](https://github.com/bigospeedrun/verifier/tree/d618465480b544b68a06073c71b26d2d83210803/submissions/dft/halitziyakartal-halitziyav9-prelogception2) provides the algorithm and already proves the same 5/2+ endpoint internally. Its published [PR 367](https://github.com/bigospeedrun/verifier/pull/367) uses the 0.0001 rate. The new result sharpens the **explicit remainder**. The leaderboard key cannot distinguish these two 5/2+ estimates. No claim is made about practical runtimes or unpublished results.

The two new proof modules are [Dyadic](Submission/Dyadic.lean) and [Envelope](Submission/Envelope.lean). [Q64Invoice](Submission/Q64Invoice.lean) uses the new price and contraction. [FivePrograms](Submission/FivePrograms.lean) carries the price through the full program. The entry point was replaced. The remaining imported v9 modules and [upstream credit file](Submission/texts/credits.lean) are preserved. The challenge and all-length reduction build on OpenAI's work. See [NOTICE](NOTICE) and [LICENSE](LICENSE).

## Check locally

Use Lean 4.34.1 and the locked Mathlib revision. Run these commands in this project with the Mathlib dependencies available.

```sh
lake build Submission
lake env lean Checks/Audit.lean
lake env lean Checks/Replay.lean
```

The audit applies the exported theorem to the verifier-generated type and prints the axioms for all five results. Replay rechecks the imported project modules sequentially. The credit file has no proof code.
