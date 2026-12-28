# From the five pages to Lean

[English](paper/common-zero.pdf) · [中文](paper/common-zero-zh.pdf) · [Independent statements](Check.lean) · [Replay instructions](VERIFICATION.md)

Each link below names a declaration in the kernel dependencies of the results. The verifier checks its source location. The count-rate proof works on unnormalized laws, so it need not construct a normalized posterior at every time. A separate theorem identifies the conditional distribution at each fixed positive time.

## 1 · The physical experiment

A rule sees the seed and earlier times. The product law supplies the initial point, two Brownian coordinates, an independent seed and the Poisson measure. A finite solution is a hypothesis of the model.

[`Paper.window_bounds`](CountingBounds/Paper/Original.lean#L31) · [`Paper.uniform_rate`](CountingBounds/Paper/Original.lean#L53) · [`Paper.long_run`](CountingBounds/Paper/Original.lean#L88)

## 2 · Ordered records

Recover the selected atoms and the prefix at any earlier deterministic time. Integrating against ordered simplices gives the actual joint law. Normalization and the total expected loss use nonnegative integrals, allowing infinite cost.

[`Paper.prefix_counted`](CountingBounds/Paper/Raw.lean#L256) · [`Paper.raw_observe`](CountingBounds/Paper/Raw.lean#L281) · [`Paper.raw_normalized`](CountingBounds/Paper/Raw.lean#L292) · [`Compensation.count`](CountingBounds/Model/Compensation.lean#L880) · [`Paper.total_losses`](CountingBounds/Paper/Tally.lean#L249)

## 3 · The Gaussian width

Finite covariance directions give all smaller widths. Dilation limits recover signed tests at the exact width, and truncation removes command bounds for a fixed record.

[`Paper.cheap_tanh`](CountingBounds/Paper/Axis.lean#L175) · [`Paper.critical_tests`](CountingBounds/Paper/Critical.lean#L165) · [`Paper.raw_tests`](CountingBounds/Paper/Uncapped.lean#L200)

## 3 · Silence

Average the command on each cell. A Gaussian square bounds a symmetric one-step kernel. Independent increments and Fatou's lemma give (7) directly on the original paths.

[`Paper.mesh_ground`](CountingBounds/Paper/Mesh.lean#L309) · [`Paper.Test.mesh_step`](CountingBounds/Paper/Mesh.lean#L442) · [`Paper.mesh_chain`](CountingBounds/Paper/Mesh.lean#L236) · [`Paper.mesh_limit`](CountingBounds/Paper/Mesh.lean#L489) · [`Paper.raw_silence`](CountingBounds/Paper/Silence.lean#L87)

## 4 · The common zero

In each total degree the two end coordinates vanish after a click. The polynomial loss passes to mixtures by testing supporting linear inequalities.

[`Paper.convolution_row_le_of_zero`](CountingBounds/Paper/Convolution.lean#L101) · [`Paper.poly_click_le`](CountingBounds/Paper/Convolution.lean#L228) · [`Paper.Paired.click`](CountingBounds/Paper/Lift.lean#L112) · [`Paper.projection_loss`](CountingBounds/Paper/Projection.lean#L92) · [`Paper.single_scale`](CountingBounds/Paper/Projection.lean#L110)

## 4 · The normalized law

The dual norm is the area norm. Damped radial tests and an extension of positive linear functionals provide the same diagonal for all the sums. Uniqueness uses the full family of tests.

[`Paper.H_sq`](CountingBounds/Paper/Dual.lean#L128) · [`Paper.diagonal_exists`](CountingBounds/Paper/Diagonal.lean#L479) · [`Paper.Diagonal.unique`](CountingBounds/Paper/Diagonal.lean#L543) · [`Paper.probability_bounds`](CountingBounds/Paper/Probability.lean#L132)

## 4 · Equalities

The Gaussian norm and overlap equal one. A count at its centre realizes (9). The ratio in (10) is maximized only at the stated parameter.

[`Paper.gaussian_H`](CountingBounds/Paper/Gaussian.lean#L60) · [`Paper.gaussian_peak`](CountingBounds/Paper/Gaussian.lean#L77) · [`Paper.gaussian_projection`](CountingBounds/Paper/Gaussian.lean#L95) · [`Paper.one_lt_b`](CountingBounds/Paper/Scalar.lean#L52) · [`Paper.ratio_maximum`](CountingBounds/Paper/Scalar.lean#L134) · [`Paper.ratio_eq_b_iff`](CountingBounds/Paper/Scalar.lean#L114)

## 5 · Summation

Integrate only the explicit time factor. The remaining factor is nonincreasing. Split off the last time and cancel the common term once it is bounded by a finite expected count.

[`Paper.antitone_ledger`](CountingBounds/Paper/Ledger.lean#L20) · [`Paper.per_record`](CountingBounds/Paper/PerRecord.lean#L84) · [`Paper.reference_last`](CountingBounds/Paper/Tally.lean#L72) · [`Paper.tally_sum`](CountingBounds/Paper/Tally.lean#L176) · [`Paper.window_sum`](CountingBounds/Paper/WindowSum.lean#L83)

## 5 · Initial laws

The finite-time theorem mixes the point-start bound. The standard Gaussian allows a smaller initial penalty.

[`Paper.all_priors`](CountingBounds/Paper/Window.lean#L28) · [`Paper.finite_horizon`](CountingBounds/Paper/Window.lean#L37) · [`Paper.gaussian`](CountingBounds/Paper/Window.lean#L60)

## 5 · What the observer knows

Mix before normalizing. The survival exponential controls the growth in the initial point without any prior moment condition. The conditional law is given only the seed and the accepted times.

[`Paper.observed_prior`](CountingBounds/Paper/Observed.lean#L26) · [`Paper.area_mom`](CountingBounds/Paper/Prior.lean#L20) · [`Paper.prior_finite`](CountingBounds/Paper/Prior.lean#L152) · [`Paper.conditional_prior`](CountingBounds/Paper/Conditional.lean#L58) · [`Paper.conditional_bounds`](CountingBounds/Paper/Conditional.lean#L29)

## Scope of the formalization

Page 2 uses the multivariate Mecke formula. Lean works through bounded regions and predictable compensation. Page 3 displays the explicit Gaussian polynomial representation (6). Lean proves the test inequalities it needs by a limiting argument. The formal conclusions are the model-facing bounds, the actual posterior inequalities, the Gaussian example and the parameter optimum. They do not include a literal derivation of (6), a formula at arbitrary stopping times or a strategy attaining the long-run infimum.
