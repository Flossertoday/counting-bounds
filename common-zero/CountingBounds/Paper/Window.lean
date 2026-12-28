module

public import CountingBounds.Paper.WindowSum

@[expose] public section

/-!
# Mixing point starts and allowing infinite expectations

The same rule acts on each slice of the product space. No prior moment
or energy bound is needed to mix the estimates over the initial position.
-/

noncomputable section
namespace CountingBounds.Paper
open Set Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Records
open Early
open Trim (trialLaw)
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {T : ℝ} {B : S × Record → ℝ → Plane}
    {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
    {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

theorem all_priors (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 ≤ T)
    (h : allowed (trialLaw (source p W) ρ P) N T B Y) :
    ENNReal.ofReal (lower T) ≤ cost (trialLaw (source p W) ρ P) Y := by
  apply Arrival.lift_position h
  intro u hu
  rw [← Direction.fixed_start W] at hu ⊢
  exact point_estimate hw hn ht hu

/-- The two expectations and the lower bound in (2). No finite cost premise. -/
theorem finite_horizon (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 < T)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) (hy : Measurable Y)
    (hthin : ∀ᵐ x ∂(p.prod (W.prod W)).prod (ρ.prod P), Monotone (Y x).2 ∧
      ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 T ∧
        b.2 ∈ Ioc 0 (q (signal b.1 x.1 - B (x.2.1,Y x) b.1))}).map Prod.fst =
          ∑ j, Measure.dirac ((Y x).2 j)) :
    let μ := (p.prod (W.prod W)).prod (ρ.prod P)
    let M := ∫⁻ x, ((Y x).1 : ℝ≥0∞) ∂μ
    M = (∫⁻ x, ∫⁻ t in Ioc 0 T,
      ENNReal.ofReal (q (signal t x.1 - B (x.2.1,Y x) t)) ∂volume ∂μ) ∧
    ENNReal.ofReal (lower T) ≤ M := by
  refine ⟨Compensation.count hn ha hy hthin, ?_⟩
  by_cases hf : cost (trialLaw (source p W) ρ P) Y = ∞
  · exact le_top.trans_eq hf.symm
  exact all_priors hw hn ht.le ⟨ha,hy,hthin,hf⟩

theorem gaussian_allowed (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 ≤ T)
    (h : allowed (trialLaw (source (heat 1) W) ρ P) N T B Y) :
    ENNReal.ofReal (b * T - κ) ≤ cost (trialLaw (source (heat 1) W) ρ P) Y := by
  rw [← Direction.unit_start hw] at h ⊢
  exact gaussian_estimate hw hn ht h

/-- With the unit complex Gaussian prior the entire start-up cost is at most κ. -/
theorem gaussian (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 < T)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) (hy : Measurable Y)
    (hthin : ∀ᵐ x ∂((heat 1).prod (W.prod W)).prod (ρ.prod P), Monotone (Y x).2 ∧
      ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 T ∧
        b.2 ∈ Ioc 0 (q (signal b.1 x.1 - B (x.2.1,Y x) b.1))}).map Prod.fst =
          ∑ j, Measure.dirac ((Y x).2 j)) :
    let μ := ((heat 1).prod (W.prod W)).prod (ρ.prod P)
    let M := ∫⁻ x, ((Y x).1 : ℝ≥0∞) ∂μ
    M = (∫⁻ x, ∫⁻ t in Ioc 0 T,
      ENNReal.ofReal (q (signal t x.1 - B (x.2.1,Y x) t)) ∂volume ∂μ) ∧
    ENNReal.ofReal (b * T - κ) ≤ M := by
  refine ⟨Compensation.count hn ha hy hthin, ?_⟩
  by_cases hf : cost (trialLaw (source (heat 1) W) ρ P) Y = ∞
  · exact le_top.trans_eq hf.symm
  exact gaussian_allowed hw hn ht.le ⟨ha,hy,hthin,hf⟩

end CountingBounds.Paper
end
