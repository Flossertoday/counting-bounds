# A 4/3 lower bound for tracking planar Brownian motion from counts alone

[Article](https://flossertoday.github.io/counting-bounds/four-thirds.html) · [Paper · 9 pages](paper/counting-bounds.pdf) · [Theorem statements](Check.lean) · [Proof map](PROOF_MAP.md) · [Verification](VERIFICATION.md) · [BibTeX](CITATION.bib)

[Back to the five-page analytic proof](README.md)

**Can a single photon counter track a diffusing point at a total cost of one count per unit time?** Even a sequence of increasingly sophisticated feedback rules cannot reach that benchmark in the model below. The infimum of long-run expected count rates is **at least 4/3**. The optimal value and whether any policy attains it remain open.

Moving the probe changes the rate at which the counter clicks. Each click reports an arrival time without a directional mark. The timing can help locate the point, and every photon spent probing contributes to the cost. The lower bound applies to all admissible policies, including randomized ones.

## One problem in three fields

| Field | What the result says |
| --- | --- |
| **Optics** | In a single-pixel model of focal-plane wavefront sensing for dark hole maintenance, total photon counts include the light used for phase diversity. The [high-contrast imaging benchmark](PRIOR_ART.md) supplies the unit. The theorem gives no corresponding bound on probe-subtracted contrast. |
| **Stochastic control** | This is partially observed stochastic control with a long-run average cost. A predictable displacement changes both the observation law and the instantaneous cost. One feedback rule must work across all horizons. |
| **Probability** | A Poisson random measure is thinned at a feedback-dependent quadratic intensity. The proof uses the likelihood of ordered arrival times, two copies of the signal, and the compensation formula for the unmarked counting process. |

## Exact statements

The hidden position is $Z_t=Z_0+(B_t^1,B_t^2)/\sqrt{2}$ in the plane. Here $Z_0$ has law $p$. The initial position, the two standard Brownian motions, the random seed and a unit-intensity Poisson random measure $\Pi$ on the positive time-height quadrant are mutually independent. Thus $\mathbb E\lVert Z_t-Z_0\rVert^2=t$.

A predictable command $a_t$ uses only the seed and arrival times strictly before $t$. The physical intensity is $\lambda_t=\lVert Z_t-a_t\rVert^2$. The count record must satisfy the thinning equation

$$
N_t=\int_{(0,t]\times(0,\infty)}\mathbf{1}_{\lbrace u\le\lambda_v\rbrace} \Pi(dv,du).
$$

Only the time $v$ of each accepted point reaches the controller. Every accepted point counts.

For any initial law with **finite second moment**, optimize over all predictable rules, seed spaces and seed laws. Use one rule, seed space and seed law across all horizons. At each finite positive horizon, require a measurable, almost surely finite ordered record satisfying the thinning equation and finite expected integrated intensity. Then

$$
c_\ast(p)=\inf_a\limsup_{T\to\infty}\frac{\mathbb E N_T}{T}\ge\frac43.
$$

For **any initial law** and any fixed positive horizon $T$, suppose there is a measurable, almost surely finite ordered record satisfying the thinning equation. Then

$$
\mathbb E N_T=\mathbb E\int_0^T\lVert Z_t-a_t\rVert^2 dt\ge\max\left(0,\frac{4T}{3}-\frac{499}{200}\right).
$$

Both expectations may be infinite. At $T=30$ the bound gives at least 37.505 counts in expectation. An individual record can have far fewer.

## What has been checked?

| Result | Evidence |
| --- | --- |
| Long-run bound and equality of attainable rate sets | Lean 4 · [Statement](Check.lean#L121) · [Proof](CountingBounds/LongRun.lean#L425) |
| Finite-time bound and compensation identity | Lean 4 · [Statement](Check.lean#L76) · [Proof](CountingBounds/FiniteTime.lean#L393) |
| A family of policies gives $c_\ast(p)\le 3\sqrt{3}/2$ for finite second moment | [Section 4](paper/comparison.tex) · Paper proof only |
| Optical normalization and scope | [Section 2](paper/main.tex) · [Related work](PRIOR_ART.md) |

Run these commands from the repository root with Git, Elan and Python 3.11+.

```sh
lake exe cache get
python scripts/verify.py
```

The [full check](VERIFICATION.md) builds 24 modules, checks axioms, replays the proofs in Lean's kernel and checks two separately written statements. For a quick file and arithmetic check without Lean, run `python scripts/verify.py --sources-only`.

## Research provenance

**Research direction and verification criteria — Yang, Zhengyin**

This project grew out of experiments on optical alignment. Yang directed the investigation of tracking costs when every probing event counts, proposed searching for a single variational principle that could yield both upper and lower bounds, and set the criteria for checking that the Lean proof starts from the stated observation model.

AI systems carried out most of the mathematical exploration, developed the proof of the 4/3 lower bound, formalized it in Lean, and drafted the research note. The note has not undergone external peer review.

## Citation and reuse

Please cite the [research note dated 27 December 2026](CITATION.bib) with the revision you used. Earlier work on this model and corrections are welcome.

[MIT License](LICENSE)
