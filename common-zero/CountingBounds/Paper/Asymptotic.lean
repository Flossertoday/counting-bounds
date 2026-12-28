module

public import CountingBounds.Paper.Scalar
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import CountingBounds.Model.Objective

@[expose] public section

/-!
# The finite-window right hand side (2) and its limiting slope

The horizon may index different experiments. Costs take values in the extended
nonnegative reals and no regularity in this index is required.
-/

noncomputable section
namespace CountingBounds.Paper

open Filter
open scoped ENNReal Topology

def lower (T : ℝ) : ℝ :=
  b * (T - Real.tanh T) - κ * (Real.tanh T / 2 + Real.log (1 + Real.tanh T))

/-- Both the warm-up term and the logarithmic correction are bounded on positive times. -/
theorem lower_tendsto : Tendsto (fun T => lower T / T) atTop (𝓝 b) := by
  let d (T : ℝ) := b * Real.tanh T + κ * (Real.tanh T / 2 + Real.log (1 + Real.tanh T))
  have hv (T : ℝ) (ht : 0 < T) : 0 ≤ Real.tanh T := by
    rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)
  have hd : Tendsto (fun T => d T / T) atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := b + κ * (1 / 2 + Real.log 2))
      ?_ ?_ tendsto_id
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
      exact add_nonneg (mul_nonneg b_pos.le (hv T ht)) (mul_nonneg κ_pos.le
        (add_nonneg (div_nonneg (hv T ht) zero_le_two)
          (Real.log_nonneg (le_add_of_nonneg_right (hv T ht)))))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
      have h := (Real.tanh_lt_one T).le
      refine add_le_add (mul_le_of_le_one_right b_pos.le h)
        (mul_le_mul_of_nonneg_left (add_le_add (by linarith) ?_) κ_pos.le)
      exact Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (hv T ht)) (by linarith)
  have hl : Tendsto (fun T => b - d T / T) atTop (𝓝 b) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub hd
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  rw [show lower T = b * T - d T by unfold lower d; ring, sub_div, mul_div_cancel_right₀ _ ht.ne']

theorem uniform {C : ℝ → ℝ≥0∞}
    (h : ∀ T, 0 < T → ENNReal.ofReal (lower T) ≤ C T) :
    ENNReal.ofReal b ≤ liminf (fun T => C T / ENNReal.ofReal T) atTop := by
  refine (ENNReal.tendsto_ofReal lower_tendsto).liminf_eq.ge.trans (liminf_le_liminf ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  rw [ENNReal.ofReal_div_of_pos ht]
  exact ENNReal.div_le_div_right (h T ht) _

end CountingBounds.Paper
end

/-!
# Passing the finite-window estimate to the original long-run objectives

The seed type and the Poisson sample type have independent universes. One
choice of seed, seed law and predictable action is used at all horizons in
each member of the set of long-run outcomes.
-/

noncomputable section
namespace CountingBounds.Paper

open Filter MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation Early
open Trim (trialLaw)
open scoped ENNReal

universe i j
variable {Γ : Type j} [MeasurableSpace Γ] {P : Measure Γ} {N : Γ → Measure Plane}
    {W : Measure DriverPath} {p : Measure Plane}

/-- The finite-window estimate restricted to the admissible policies in the infimum. -/
abbrev WindowLower (p : Measure Plane) (W : Measure DriverPath) (P : Measure Γ)
    (N : Γ → Measure Plane) : Prop :=
  ∀ (S : Type i) [MeasurableSpace S] (ρ : Measure S) [IsProbabilityMeasure ρ]
    (A : S × Record → ℝ → Plane) (Y : Space × S × Γ → Record) (T : ℝ), 0 < T →
    Link.reads (trialLaw (source p W) ρ P) N T A Y →
    ENNReal.ofReal (lower T) ≤ cost (trialLaw (source p W) ρ P) Y

/-- The infimum of the limsups inherits the common finite-window estimate. -/
theorem objective (h : WindowLower.{i} p W P N) :
    ENNReal.ofReal b ≤ sInf (Prod.fst '' Arrival.outcomes.{i} p W P N) := by
  apply le_sInf
  rintro _ ⟨z, ⟨S, _, ρ, A, Y, hρ, hY, he, _⟩, rfl⟩
  rw [he]
  refine le_trans (uniform (C := fun T => cost (trialLaw (source p W) ρ P) (Y T)) ?_)
    liminf_le_limsup
  exact fun T ht => h S ρ A (Y T) T ht (hY T ht)

/-- The moment assumption supplies an admissible zero command. The lower
bound itself and the equality of the two attainable sets need no such moment. -/
theorem objectives [IsProbabilityMeasure P] [IsProbabilityMeasure W] [IsProbabilityMeasure p]
    (hw : IsBrownianReal coord W) (hn : Raw P N)
    (hp : (∫⁻ x, ENNReal.ofReal (q x) ∂p) ≠ ∞)
    (h : WindowLower.{i} p W P N) :
    let z := Arrival.outcomes.{i} p W P N
    z.Nonempty ∧ Prod.fst '' z = Prod.snd '' z ∧
      ENNReal.ofReal b ≤ sInf (Prod.fst '' z) ∧
      ENNReal.ofReal b ≤ sInf (Prod.snd '' z) := by
  have he := Arrival.same_set.{i} (p := p) (W := W) hn
  have hb := objective h
  exact ⟨Arrival.nonempty hw hn hp, he, hb, hb.trans_eq (congrArg sInf he)⟩

end CountingBounds.Paper
end
