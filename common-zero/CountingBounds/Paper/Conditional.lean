module

public import CountingBounds.Paper.Probability
public import CountingBounds.Paper.Observed
public import CountingBounds.Paper.Prior

@[expose] public section

/-!
# The two-copy estimate for the actual conditional distribution

At every deterministic positive time, condition on the visible seed and
the accepted times. Every prior has width tanh T. A unit complex
Gaussian or its translate has the stronger width one.
-/

noncomputable section
namespace CountingBounds.Paper
open Set Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Records
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {T i : ℝ} {B : S × Record → ℝ → Plane}
    {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
    {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}

/-- Equations (8)–(10) on the genuine posterior, without an action cap. -/
theorem conditional_bounds (hw : IsBrownianReal coord W) (hn : Raw P N)
    (hi : i = 0 ∨ i = 1) (ht : 0 < T)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) (hy : Measurable Y)
    (hthin : ∀ᵐ x ∂(model W i y).prod (ρ.prod P), Monotone (Y x).2 ∧
      ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 T ∧
        b.2 ∈ Ioc 0 (q (signal b.1 x.1 - B (x.2.1,Y x) b.1))}).map Prod.fst =
          ∑ j, Measure.dirac ((Y x).2 j)) :
    let μ := (model W i y).prod (ρ.prod P)
    let obs := fun x : Space × S × Γ => (x.2.1,Y x)
    let post := condDistrib (fun x : Space × S × Γ => signal T x.1) obs μ
    ∀ᵐ d ∂μ.map obs,
      ProjectionBounds ((post d).map (fun z => Direction.center (v i T) (z - B d T))) := by
  have hv := v_pos (i := i) ht.le (.inl ht)
  filter_upwards [observed hw hn ha hy hthin] with d hd
  rw [hd.2]
  exact posterior_bounds
    (raw_tests hw hi ht.le hv ((Canonical.policy B ha).section d) y (B d T) d.2)
    (endpoint_ac hw hi hv y (B d T)) hd.1

/-- Any initial law admits the critical-width tests on a fixed positive window. -/
theorem prior_tests {p : Measure Plane} [IsProbabilityMeasure p] {a : ℝ → Plane}
    (hw : IsBrownianReal coord W) (ht : 0 < T) (ha : Measurable a) (c : Plane) (r : Record) :
    PairTest.Tests (source p W) (rawWeight a r T) (endpoint (v 0 T) c T) :=
  mixed_tests hw ht ha c r
    (prior_finite hw ht (v_pos ht.le (.inl ht)) ha c r (area_mom hw ht))

/-- At width tanh T, (8)–(10) hold for the conditional law given only the seed
and the accepted times. The prior needs no moments, even when the mean count
is infinite. The null set is allowed to depend on T. -/
theorem conditional_prior {p : Measure Plane} [IsProbabilityMeasure p]
    (hw : IsBrownianReal coord W) (hn : Raw P N)
    (ht : 0 < T)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) (hy : Measurable Y)
    (hthin : ∀ᵐ x ∂(source p W).prod (ρ.prod P), Monotone (Y x).2 ∧
      ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 T ∧
        b.2 ∈ Ioc 0 (q (signal b.1 x.1 - B (x.2.1,Y x) b.1))}).map Prod.fst =
          ∑ j, Measure.dirac ((Y x).2 j)) :
    let μ := (source p W).prod (ρ.prod P)
    let obs := fun x : Space × S × Γ => (x.2.1,Y x)
    let post := condDistrib (fun x : Space × S × Γ => signal T x.1) obs μ
    ∀ᵐ d ∂μ.map obs,
      ProjectionBounds ((post d).map (fun z => Direction.center (tanh T) (z - B d T))) := by
  filter_upwards [observed_prior (p := p) (v 0 T) hw hn ha hy hthin] with d hd
  rw [show tanh T = v 0 T by simp [v],hd.2]
  exact posterior_bounds
    (prior_tests hw ht ((Canonical.policy B ha).section d) (B d T) d.2)
    (mixed_ac hw ht (B d T)) hd.1

end CountingBounds.Paper
end
