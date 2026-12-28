# Why one count per unit time is out of reach

[English PDF](paper/common-zero.pdf) · [中文 PDF](paper/common-zero-zh.pdf) · [Theorem statements](Check.lean) · [Proof map](PROOF_MAP.md) · [Verify](VERIFICATION.md) · [BibTeX](CITATION.bib)

**A five-page analytic lower bound for tracking planar Brownian motion from counts alone.** This directory is a standalone Lean project. It uses no numerical certificate.

## Finite time

A point $Z_t=Z_0+(W_t^1+iW_t^2)/\sqrt2$ moves in the plane. A probe $a_t$ uses only an independent random seed and earlier arrival times. A unit Poisson random measure, independent of the seed and signal, is thinned at intensity $|Z_t-a_t|^2$. Every arrival counts, and no direction or height is reported. Assume the feedback equation on page 1 has a measurable finite record on the window in question.

Set

$$
v=\tanh T,\qquad y_*=\frac{12+\sqrt{42}}{34},\qquad
b=\frac{\sqrt{42}}{3}-1,\qquad \kappa=\frac{1}{1/2+\sqrt{1+2y_*^2}}.
$$

For every initial law and $T>0$, even if the expectations are infinite,

$$
\mathbb E N_T=\mathbb E\int_0^T |Z_t-a_t|^2\,dt
\ \ge\ \max\left\{\log\cosh T,\ b(T-v)-\kappa\left(\frac v2+\log(1+v)\right)\right\}.
$$

For a standard complex Gaussian start, $\mathbb E N_T\ge bT-\kappa$. The unit convention is the area density $\pi^{-1}\exp(-|z|^2)$.

## Which limit?

* Choose a different rule, seed law and seed space for each horizon if desired. The **lower limit** of the expected average count rate is still at least $b$.
* For a prior with finite second moment, take a single rule, seed space and law working at every horizon with finite expected integrated intensity on every bounded window. Take the **upper limit** of its expected average rate, then the **infimum** over these choices. The attainable long-run rate sets for counts and integrated intensity agree, are nonempty, and have infimum at least $b$.

The maximum in equation (10) is achieved only at $y_*$. A centred Gaussian achieves equality in the single-click loss (9). Neither calculation settles the optimal long-run cost or its attainment. A [separate longer proof](https://flossertoday.github.io/counting-bounds/counting-bounds.pdf) gives the stronger constant $4/3$.

## The proof in one example

Click at the centre of a Gaussian $G$. Before the click, $2\pi\int G^2=1$. After the click the density is $|z|^2 G(z)$ and its squared norm is $1/2$ in the same units. With two copies, the middle term of the degree-two projection is the only one left. For general posteriors a common zero removes both end coefficients at every degree. Page 4 sums the loss. Page 5 pays for the intervening silence and cancels the contributions at the click times.

At every fixed positive time, the two-copy bounds (8)–(10) hold almost surely given just the seed and times. The initial law may lack moments. See [the proof map](PROOF_MAP.md) for the precise scope of the formal argument.

## Check the project

Run in this directory with Git, Elan and Python 3.11+.

```sh
lake exe cache get
python scripts/verify.py
```

A source-only check is available with `python scripts/verify.py --sources-only`. [Verification](VERIFICATION.md) also covers fresh builds and typesetting both editions.

**Research direction and verification criteria — Yang, Zhengyin.** AI systems carried out most of the exploration, proof development, formalization and writing. The note has not undergone external peer review.

[MIT License](LICENSE)
