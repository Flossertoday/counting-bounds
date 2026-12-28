# Why one count per unit time is out of reach

[Five-page paper](common-zero/paper/common-zero.pdf) · [中文版](common-zero/paper/common-zero-zh.pdf) · [Lean statements](common-zero/Check.lean) · [Proof map](common-zero/PROOF_MAP.md) · [Self-contained Lean project](docs/common-zero-lean.zip) · [BibTeX](common-zero/CITATION.bib)

A probe tracks a point diffusing in the plane. A single counter reports **when** it clicks, with no direction or other mark. Moving the probe changes the rate at which it learns about the point. Every click spent probing counts.

Can better and better feedback rules bring the long-run expected count rate down to one? **No.** In the normalization below, the five-page proof gives

$$
c_\ast(\mu)\ \ge\ \frac{\sqrt{42}}{3}-1\ =\ 1.160246899\ldots
$$

The key is a common zero. A click multiplies the posterior density by the squared distance from the probe and then renormalizes it. In coordinates based at the probe, each analytic factor loses its constant term. With two copies of the same posterior, this removes *both* ends of a binomial projection. Page 4 computes the loss exactly enough to get a uniform gap above one.

## What the theorem covers

Let $Z_t=Z_0+(W_t^1+iW_t^2)/\sqrt2$, with independent standard Brownian motions. The initial position, both motions, the random seed and the unit Poisson random measure are independent. A predictable probe $a_t$ uses the seed and strictly earlier counts. It accepts a point at time $t$ and height $h$ exactly when $0<h\le |Z_t-a_t|^2$. The heights stay hidden. The record must be a measurable, almost surely finite solution on each window under consideration.

* **Any initial law, any finite window.** The expected count equals the expected integrated intensity. Both may be infinite. See the [finite-time formula](common-zero/README.md). Even if the controller and its randomization change with the horizon, the lower limit of $\mathbb E N_T/T$ is at least $\sqrt{42}/3-1$.
* **One controller for all horizons.** For a prior with finite second moment, fix one seed space, law and rule, requiring finite expected integrated intensity on every finite window. Take the upper limit of $\mathbb E N_T/T$, then the infimum over these controllers. This is $c_\ast(\mu)$.
* **The actual posterior.** At each fixed positive time the two-copy inequalities hold almost surely given the seed and observed times. No prior moment assumption is needed.

## Two proofs of a strict gap

| Start here | Long-run lower bound | Method |
| --- | ---: | --- |
| [Five pages](common-zero/paper/common-zero.pdf) · [Lean](common-zero/) | $\sqrt{42}/3-1$ | One common zero, a Gaussian kernel estimate and one real parameter. All steps are analytic. |
| [Nine pages](paper/counting-bounds.pdf) · [Lean](FOUR_THIRDS.md) | $4/3$ | A stronger estimate with a separate rational certificate. |

The analytic proof is independent of the certificate. Its constant maximizes the ratio in equation (10). The optimal tracking cost and attainment remain open. The [optical comparison](PRIOR_ART.md) explains how other ways of charging for probe light change the question.

## Check the five-page proof

The two papers have independent Lean projects. From the repository root, with Git, Elan and Python 3.11+ installed, run

```sh
cd common-zero
lake exe cache get
python scripts/verify.py
```

[Verification details](common-zero/VERIFICATION.md) cover a fresh build, kernel replay, axiom checks and separate statements of the theorem and the posterior bounds. The original [certificate project](VERIFICATION.md) stays at the root so that existing source links keep working.

## Provenance

**Research direction and verification criteria — Yang, Zhengyin**

The project grew out of optical alignment experiments. Yang set the total-count objective and the criteria for starting the formal proof at the observation model. AI systems carried out most of the mathematical exploration, proof development, Lean formalization and writing. These research notes have not undergone external peer review.

[Article](https://flossertoday.github.io/counting-bounds/) · [Analytic note citation](common-zero/CITATION.bib) · [4/3 citation](CITATION.bib) · [MIT License](LICENSE)
