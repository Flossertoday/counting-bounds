# Why one count per unit time is out of reach

[Paper](common-zero.pdf) · [中文](common-zero-zh.pdf) · [Lean project](common-zero-lean.zip) · [Statements](CommonZero.lean) · [Proof map](https://github.com/Flossertoday/counting-bounds/blob/a3c930990019391d767434a47947bd0ea38fdf2b/common-zero/PROOF_MAP.md) · [BibTeX](common-zero.bib)

Research note, 28 December 2026. A planar Brownian signal with mean square displacement one per unit time is observed only through arrival times. A predictable command $a_t$ uses an independent seed and the strict past of the unmarked count process. It thins an independent unit-intensity Poisson random measure on the positive quadrant at rate $|Z_t-a_t|^2$. The seed, initial position and the two Brownian coordinates are independent. Every accepted point counts, including those spent probing.

## The bound

Take $T>0$ and any initial law. Suppose the feedback equation has a measurable finite record. With $v=\tanh T$, $y_*=(12+\sqrt{42})/34$, $b=\sqrt{42}/3-1$ and $\kappa=1/(1/2+\sqrt{1+2y_*^2})$,

$$
\mathbb E N_T=\mathbb E\int_0^T |Z_t-a_t|^2\,dt
\ge\max\{\log\cosh T,\ b(T-v)-\kappa[v/2+\log(1+v)]\}.
$$

The expectations may be infinite. For a standard complex Gaussian start, $\mathbb E N_T\ge bT-\kappa$. Even when the seed space, law and controller change with the horizon, the lower limit of $\mathbb E N_T/T$ is at least $b>1$.

In the long-run objective take a prior with finite second moment. Fix one seed space, law and controller. Require a measurable finite solution and finite expected integrated intensity on each finite window. Take the upper limit of the expected count per unit time and then the infimum over controllers. This infimum is at least $b$.

## Why a click matters

In probe coordinates write the normalized density as $q$ and put $S(q)^2=2\pi\int q^2$. A click replaces $q$ by $q^+=|z|^2 q/R$, where $R$ is the second moment. In two independent copies conditioned on the same record, the zero at the probe deletes both end coordinates of a binomial projection. Summing the loss gives

$$
R^2 S(q^+)^2\le R^2-d^2/2,\qquad
d=4\int |z|^2 e^{-|z|^2}q(z)\,d^2 z .
$$

A Gaussian clicked at its centre realizes equality. The paper combines this with decay between counts and a cancellation over all records. The coefficient $b$ maximizes the one-parameter ratio in (10). The [longer proof](four-thirds.html) gives $4/3$ with a separate certificate. Neither result determines the optimal rate.

The [article](index.html) illustrates a Gaussian clicked at $(a,0)$. The plotted cross-section on the real axis has prior height $e^{-x^2}$ and updated height $(x-a)^2 e^{-x^2}/(1+a^2)$, both in units of $1/\pi$. For this family $R=1+a^2$ and $S(q^+)^2=1-1/(2R^2)$ by integrating the squared Gaussian. The interactive figures are illustrations.

## Verification

In the unpacked `common-zero` project, run `lake exe cache get` and `python scripts/verify.py --fresh`. The Lean proof starts at the observation law, proves the finite and long-run bounds and treats the conditional law at each fixed positive time. It uses a limiting test argument in place of the explicit polynomial representation (6).

Research direction and verification criteria by Yang, Zhengyin. AI systems carried out most of the exploration, proof development, formalization and writing. No external peer review.
