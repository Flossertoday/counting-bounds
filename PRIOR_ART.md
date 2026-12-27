# Which bound is being compared?

The result concerns one unmarked count record. The displacement from the starting point has two independent Brownian coordinates of variance rate $1/2$. A predictable displacement sets the intensity to the squared Euclidean error. An independent unit-intensity Poisson random measure supplies the points [thinned at that intensity](Check.lean#L60). All events count towards the objective. The claim quantifies over the entire admissible policy class.

## The optical benchmark

In [Pogorelyuk et al. (2021), §4.1, Eq. (28)](https://arxiv.org/pdf/2108.03269#page=18) the left side subtracts the probe intensity. The right side gives the unit used here. [Figure 6](https://arxiv.org/pdf/2108.03269#page=19) compares total contrast against that unit. The [closing observation in §5](https://arxiv.org/pdf/2108.03269#page=24) concerns the need for phase diversity and the possible unattainability of a proposed bound in wavefront sensing.

The authors did not formulate $c_\ast(p)$. Even if no policy attains the value one, a sequence of policies might approach it. The theorem here excludes that possibility for the stated continuous-time **total-count** objective. It gives no such conclusion for probe-subtracted residuals or for general coronagraphs.

## Closely related results

| Work and location | What is optimized or measured |
| --- | --- |
| [Gabor et al. (2008), pp. 2–4](https://arxiv.org/pdf/0803.4438#page=2) | The time spent dithering to maintain a dark fringe. A fraction of observing time has different units from a normalized count rate. |
| [Pogorelyuk et al. (2022), §4.2, Eq. (28) and Fig. 7](https://dspace.mit.edu/server/api/core/bitstreams/96f82a19-8ebb-4e88-a5f0-1ad2076fdc8f/content#page=14) | Probe light already enters the total. The calculation of the probe trade-off uses batch estimation and neglects drift in that step. |
| Manojkumar et al., [parameter scan, Table 4](https://arxiv.org/pdf/2503.16720#page=8), [adaptive probing, Eqs. (16)–(17)](https://arxiv.org/pdf/2610.20835#page=5), [testbed, Fig. 5](https://arxiv.org/pdf/2610.38014#page=6) | Comparisons for selected controllers. A gap in such a comparison leaves open what other controllers can do. |
| [Mikos-Nuszkiewicz et al., pp. 3–5](https://arxiv.org/pdf/2405.01973#page=3) | Dark-port clicks guide correction of a scalar diffusing phase. The periodic intensity, time slots and on/off detector differ from planar squared error and exact arrival times. |
| [Lucas and Hornberger, Eqs. (23)–(24)](https://arxiv.org/pdf/1312.1167#page=4) | A branchwise displacement minimizes an instantaneous jump rate in a quantum trajectory expansion. The objective here is cumulative. |
| [Schultze and Grubmüller, Eqs. (1)–(7)](https://arxiv.org/pdf/2510.25654#page=1) | A fixed emitter is localized by choosing an illumination minimum to maximize expected information gain per step. |
| [Vogler et al. (2025), Eq. (1) and Fig. 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC12618476/) | MINFLUX tracking of moving particles. The localization bound and trackable diffusion rates depend on a prescribed scan pattern, photon limit and dwell time. |
| [Xiong and Yang, Assumption 4](https://arxiv.org/pdf/2606.10844#page=4) | A stochastic maximum principle for counting observations with total intensity bounded above and bounded away from zero. Squared distance has neither bound. |

## Search scope

On 27 December 2026 we checked the 2021 paper and its forward citations in [OpenAlex](https://api.openalex.org/works?filter=cites:W3192866243&per_page=100&select=id,doi,title,publication_year,open_access), [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.3847/1538-4365/ac126d?fields=citations.title,citations.year,citations.externalIds) and [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.3847/1538-4365/ac126d). We also searched for Brownian tracking with counting observations, adaptive displacement, dark-hole maintenance, optical nulling, point-process control, MINFLUX and jump-rate minimization.

We did not find an earlier proof of the same strict gap under the same assumptions. This is a scoped search result. Citation indices overlap and have gaps. Some older material, including [Snyder and Rhodes (1972)](https://doi.org/10.1016/0005-1098(72)90085-4), was screened only through metadata, abstracts and related literature. The proof makes no priority claim and uses no theorem from these comparisons.
