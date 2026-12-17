# How the smaller remainder arises

**Proof by [Luka Spinoti](https://github.com/LSpinoti), with OpenAI Codex.** The argument refines Halit Ziya KARTAL’s analysis of the Walsh recurrence.

Let $T=\ln n, L=\ln T, R=\ln L, S=\ln R$. These quantities are used only as n tends to infinity. In the discrete recurrence write $\ell(x)=\lfloor\log_2 x\rfloor$, with $\ell(0)=0$.

[KARTAL's earlier analysis](https://github.com/bigospeedrun/verifier/blob/d618465480b544b68a06073c71b26d2d83210803/submissions/dft/halitziyakartal-halitziyav9-prelogception2/Submission/FivePrograms.lean) gives $n\sqrt T L^{5/2}\exp(\sqrt R)$ as a majorant. The change is in the induction that pays for recursive Walsh transforms. The transform identities and the machine model are unchanged.

## The induction

For a width k, put $y=\ell(k)+1$ and $t=\ell(y)$. The per-entry price used by the existing compiler is

$$
 W(k)=1+\left\lfloor\sqrt{(k+1)A(y)}\right\rfloor,
 \qquad A(y)=y^4 2^{b(t)}.
$$

The child parameter is $z=43 D(k)$, where $D(k)=\lceil\sqrt{(y-1)(t+1)}\rceil$ for large k. In [Q64Invoice](Submission/Q64Invoice.lean), `contract` needs, eventually for each fixed natural C,

$$
 C A(z)y^2(t+1)^3\le A(y).
$$

Since $z^2\le 9245 y(t+1)$, it suffices to pay $C\cdot9245^2 (t+1)^5$ from the change in $2^b$. Paying this factor independently at each recursive level is where the new estimate gains.

## An integer measure that halves

Set $s=\ell(z)$. We have $2s\le t+\ell(t)+16$. The extra logarithm prevents direct halving. Define

$$
 a(t)=\max(0,t-\ell(t)-24),\qquad j(t)=\ell(a(t)).
$$

Eventually $t+1\le 2a(t)$. If $4s\le t$, this gives $2a(s)\le a(t)$ immediately. Otherwise $\ell(s)\ge\ell(t)-2$, and substitution into the inequality for $2s$ gives the same conclusion. Thus $j(s)+1\le j(t)$ for all large t, uniformly in the child. See `child_log`, `child_halves` and `child_band` in [Dyadic](Submission/Dyadic.lean).

Take

$$
 B(j)=5j(j+1)/2+j\ell(j),\qquad
 b(t)=\min(\lfloor\sqrt t\rfloor,B(j(t))).
$$

The minimum preserves the elementary size estimates used elsewhere. It equals the second argument eventually. Writing $j=j(t)$, the drop in the budget is at least $5j+\ell(j)$. The first term handles the growing part of $(t+1)^5$ because $t+1\le 2^{j+2}$. The remaining factor $2^{\ell(j)}$ eventually exceeds any fixed multiple of $2^{10}$. This proves `absorbs_step` and hence the original contraction requirement with the smaller price.

## Passing to the DFT

The existing packed construction has eventual volume at most $37n$, depth $O(L)$ and width $g=O(T/L)$. At that width $y=O(L)$ and $t\le 3R$ eventually. For $u=(\ln 3+S)/\ln 2$, the extra natural logarithm in W is at most

$$
 \frac{\ln 2}{2}\left(\frac52 u(u+1)+u\frac{\ln u}{\ln 2}\right).
$$

Dividing by $S^2$ gives the limit $5/(4\ln 2)$. The factor 1/2 comes from the square root in W. [Envelope](Submission/Envelope.lean) proves this limit and controls the change in length for convolution. [FivePrograms](Submission/FivePrograms.lean) bounds the total charged work, including preparation, by

$$
 O\!\left(n L\sqrt{T/L}\,L^2\exp(cS^2)\right)
 =O\!\left(n\sqrt T L^{5/2}\exp(cS^2)\right)
 \quad\text{for every }c>5/(4\ln 2).
$$

Since $S^2=o(\sqrt R)$, the ratio of the new majorant to the old one tends to zero. This compares proved upper bounds. It does not give a lower bound on the previous program's running time. Also $S^2=o(R)$, so the extra factor fits within $L^\varepsilon$ for every fixed positive epsilon. The explicit remainder still grows, and the proof does not attain the bare exponent 5/2.
