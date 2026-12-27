# From the paper to Lean

Start with the [experiment](Check.lean#L23), [information available to the controller](Check.lean#L39), [thinning rule](Check.lean#L60) and [all-horizon objective](Check.lean#L110). The [note](paper/counting-bounds.pdf) uses complex notation for a pair of real coordinates. Add the prefix `CountingBounds.` to the library names below.

## 3.1  The endpoint law at a fixed record

- Integrate out the Poisson driver. [`Hidden.Points.record_law`](CountingBounds/Model/Times.lean#L417)
- Separate a Gaussian direction and control the tilted law. [`ShiftTest.tilt_positive`](CountingBounds/Gaussian/Tilt.lean#L207) · [`Records.test`](CountingBounds/Gaussian/Endpoint.lean#L261)

## 3.2  A potential and its change at a count

- Choose a bounded radial test. [`PairTest.choose`](CountingBounds/Certificate/Moments.lean#L215)
- Combine survival between events with the jump at an event. [`Records.evolution`](CountingBounds/Evolution/Price.lean#L365) · [`Records.change_fee`](CountingBounds/Evolution/Price.lean#L455)

## 3.3  The rational certificate

- Compute the radial moments. [`PairTest.Family.heat`](CountingBounds/Certificate/Rotation.lean#L42)
- Check the small degrees and the polynomial tails. [`TwoCopy.small_rows`](CountingBounds/Certificate/Weights.lean#L77) · [`TwoCopy.tail_rows`](CountingBounds/Certificate/Weights.lean#L81)
- Sum the corrected quadratic forms. [`TwoCopy.correctedTrace`](CountingBounds/Certificate/Weights.lean#L533) · [`PairTest.certificate`](CountingBounds/Certificate/Moments.lean#L342)
- Transfer the inequality to two path copies. [`PairTest.Tests.center`](CountingBounds/Certificate/Comparison.lean#L431) · [`Records.comparison`](CountingBounds/Gaussian/Endpoint.lean#L443)

## 3.4  Summing over records

- Identify the expectation and match the child record at its last event. [`Arrival.actual_earlier`](CountingBounds/Summation/Expected.lean#L320) · [`Arrival.same_price`](CountingBounds/Summation/Append.lean#L328)
- Keep both boundary terms when summing over an interval. [`Rescale.boundary`](CountingBounds/Startup.lean#L382) · [`Rescale.period`](CountingBounds/Startup.lean#L441)
- Control the scale after an initial delay and pass to a rate. [`Rescale.contract`](CountingBounds/Startup.lean#L89) · [`Arrival.delay`](CountingBounds/LongRun.lean#L109) · [`Arrival.asymptotic`](CountingBounds/LongRun.lean#L215)

## 3.5  The initial interval and general policies

- Compare successive scales. [`Rescale.transformed`](CountingBounds/Startup.lean#L172) · [`Rescale.switch`](CountingBounds/Startup.lean#L317)
- Obtain the uniform additive constant. [`Rescale.Run.chain`](CountingBounds/FiniteTime.lean#L258) · [`Rescale.Run.final`](CountingBounds/FiniteTime.lean#L333)
- Identify expected counts with integrated intensity. [`Compensation.count`](CountingBounds/Model/Compensation.lean#L880)
- Remove the bounded-command restriction. [`Trim.survives`](CountingBounds/Model/Truncation.lean#L272) · [`Trim.lift_bound`](CountingBounds/Model/Truncation.lean#L617)
- Apply the finite-window estimate. [`Rescale.finite_horizon`](CountingBounds/FiniteTime.lean#L393) · [Restatement](Check.lean#L76)
- Take the infimum over policies. [`Arrival.four_thirds`](CountingBounds/LongRun.lean#L425) · [Restatement](Check.lean#L121)

The two proofs share the fixed-record calculation. The long-run proof can use a delay depending on the slope. The finite-window proof controls the initial cost uniformly. [Section 4](paper/comparison.tex) gives a separate upper bound by hand.
