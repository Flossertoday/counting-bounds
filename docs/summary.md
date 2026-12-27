# A 4/3 lower bound for tracking planar Brownian motion from counts alone

Research note, 27 December 2026 · [Full text](counting-bounds.pdf) · [BibTeX](CITATION.bib) · [Lean sources](counting-bounds-lean.zip)

## Abstract

How few photons can a probe count while tracking a moving point? We study planar Brownian motion observed through a single counter. It thins an independent unit-intensity Poisson random measure at a rate equal to the squared tracking error. The controller sees only past arrival times and an independent random seed. With unit mean square displacement per unit time and all probe photons counted, every admissible policy has long-run expected count rate at least 4/3 whenever the initial law has finite second moment. A finite-time bound holds for any initial law. Lean 4 verifies both lower bounds.

## The experiment

The signal is $Z_t=Z_0+(B_t^1,B_t^2)/\sqrt2$ in $\mathbb R^2$. Here $Z_0$ has law $p$. The initial state, the two standard Brownian motions, the random seed and the unit-intensity Poisson random measure $\Pi$ on the positive time-height quadrant are mutually independent. Only exact unmarked event times reach the controller. A predictable command $a_t$ uses the seed and times strictly before $t$. The observation equation is

$$
N_t=\int_{(0,t]\times(0,\infty)}\mathbf 1_{\lbrace u\leq \lVert Z_v-a_v\rVert^2\rbrace} \Pi(dv,du).
$$

## Theorem scope

- **Finite horizon.** For any prior and any positive horizon $T$, assume a measurable ordered record that is almost surely finite and satisfies the equation. Then $\mathbb E N_T=\mathbb E\int_0^T\lVert Z_t-a_t\rVert^2dt\geq\max(0,4T/3-499/200)$. Expectations can be infinite. See `Paper.finite_horizon` and `CountingBounds.Rescale.finite_horizon`.
- **Long run.** For $p$ of finite second moment, require a record as above and finite expected integrated intensity at every finite positive horizon. One rule, seed space and seed law serve all horizons. The infimum over these policies satisfies $c_\ast(p)=\inf_a\limsup_{T\to\infty}\mathbb E N_T/T\geq4/3$. The attainable rate sets for counts and integrated loss agree. See `Paper.four_thirds` and `CountingBounds.Arrival.four_thirds`.
- **Upper comparison.** A family of eight-probe policies gives $c_\ast(p)\leq3\sqrt3/2$ for finite second moment. Section 4 gives a paper proof. The sharp value and attainment are open.

## Connections to the literature

**Optics.** Single-pixel high-contrast imaging and focal-plane wavefront sensing motivate this photon-counting model. With Brownian electric-field variance rate $q$ per coordinate and photon flux parameter $\Phi$, set $C_{\mathrm{ref}}=\sqrt{2q/\Phi}$ and $v=t\sqrt{2q\Phi}$. Divide field and command by $\sqrt{C_{\mathrm{ref}}}$ to get the unit model. The objective includes probe photons. [Pogorelyuk et al. (2021), Eq. (28)](https://arxiv.org/pdf/2108.03269#page=18) subtracts probe light. [Figure 6](https://arxiv.org/pdf/2108.03269#page=19) compares total contrast against that reference. The theorem applies to the stated total-count model, with no general conclusion about probe-subtracted contrast.

**Stochastic control.** Partially observed control with active sensing and a long-run average cost. The same predictable displacement sets both the information available through the counting process and the instantaneous loss. The lower bound is uniform over admissible feedback laws.

**Probability.** The driving Poisson random measure has unit intensity. The controlled point process has quadratic intensity that can vanish or grow without bound. The proof uses compensation, ordered arrival-time likelihoods and two independent Brownian paths weighted by the same record likelihood.

## Verification

The two lower bounds are formalized in Lean 4.36.0. The [statement file](Check.lean) reconstructs the observation rule and policy quantifiers. The optical interpretation and the upper comparison are outside the formal proofs. AI systems assisted the research, formalization, writing and internal checks. No external peer review.

## References

1. Pogorelyuk, L., Pueyo, L., Males, J. R., Cahoy, K., and Kasdin, N. J. (2021). [Information-theoretical limits of recursive estimation and closed-loop control in high-contrast imaging](https://doi.org/10.3847/1538-4365/ac126d). The Astrophysical Journal Supplement Series 256, 39.
2. Pogorelyuk, L., et al. (2022). [Dark hole maintenance with modal pairwise probing in numerical simulations of Roman coronagraph instrument](https://doi.org/10.1117/1.JATIS.8.1.019002). Journal of Astronomical Telescopes, Instruments, and Systems 8, 019002.
3. Manojkumar, S., et al. (2026). [Focal plane modal estimation of high-order wavefront drifts on coronagraphic testbeds](https://doi.org/10.1117/12.3103137). Proceedings of SPIE.
