module

public import CountingBounds.Paper.Tally
public import CountingBounds.Paper.PerRecord
public import CountingBounds.Paper.Asymptotic

@[expose] public section

/-!
# The reference bound on page 1

Integrating the mass test alone gives the unit asymptotic benchmark.
The stronger bound uses the common zero created by an observation.
-/

noncomputable section
namespace CountingBounds.Paper

open Set Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Records
open Early Arrival
open Trim (trialLaw)

variable {W : Measure DriverPath} [IsProbabilityMeasure W]
    {T : ℝ}

theorem lintegral_v_zero (hT : 0 ≤ T) :
    (∫⁻ t in Ioc 0 T, ENNReal.ofReal (v 0 t)) = ENNReal.ofReal (log (cosh T)) := by
  have hd (t : ℝ) (_ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun t => log (cosh t)) (v 0 t) t := by
    simpa [v, tanh_eq_sinh_div_cosh] using (hasDerivAt_cosh t).log (cosh_pos t).ne'
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] v 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using v_nonneg 0 ht.1.le
  have hc := continuous_v 0
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc (μ := volume)) hnn,
    ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp

variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {B : S × Record → ℝ → Plane} {y : Plane}
    {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}

theorem point_baseline (hw : IsBrownianReal coord W) (hn : Raw P N)
    (hT : 0 ≤ T) (h : counted (trialLaw (model W 0 y) ρ P) N T B Y) :
    ENNReal.ofReal (log (cosh T)) ≤ cost (trialLaw (model W 0 y) ρ P) Y := by
  rw [← lintegral_v_zero hT,
    ← weighted_stocks hw hn h (continuous_v 0).measurable.ennreal_ofReal,
    ← total_losses hw hn h]
  apply lintegral_mono
  intro d
  have ha := (Canonical.policy B h.1).section d
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht₀ := (le_begin d.2 0).trans ht.1.le
  exact (ENNReal.ofReal_mul (v_nonneg 0 ht₀)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (raw_rate_floor hw (.inl rfl) ht₀ ha y d.2))

end CountingBounds.Paper
end

/-!
# Count lower bounds for all predictable actions

Before specializing the parameter, the full window bound holds for
every member of the analytic family. Only the empty record at time
zero contributes to the residual opening price.
-/

noncomputable section
namespace CountingBounds.Paper
open Set Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Records
open Early Arrival
open Trim (trialLaw)
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {T i z : ℝ} {B : S × Record → ℝ → Plane}
    {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
    {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}

theorem window_sum (hw : IsBrownianReal coord W) (hn : Raw P N) (hi : i = 0 ∨ i = 1)
    (hT : 0 ≤ T) (h : allowed (trialLaw (model W i y) ρ P) N T B Y)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∫⁻ t in Ioc 0 T, ENNReal.ofReal (A z * v i t ^ 2)) ≤
      ENNReal.ofReal i + (ENNReal.ofReal (D z) * cost (trialLaw (model W i y) ρ P) Y +
        ∫⁻ t in Ioc 0 T, ENNReal.ofReal (err i t)) := by
  let ν := model W i y
  refine tally hw hn hT h (F := rawTable i ν B)
    (rawTable_meas hw hi y h.1)
    ((continuous_const.mul ((continuous_v i).pow 2)).measurable.ennreal_ofReal)
    (continuous_err i).measurable.ennreal_ofReal ?_ ?_ ?_
  · intro d hd
    rcases hi with rfl|rfl
    · simp [rawTable, stake, v]
    have ha := (Canonical.policy B h.1).section d
    exact ENNReal.ofReal_le_ofReal ((value_le hw (.inr rfl) le_rfl ha y d.2).trans
      (empty_mass hw 1 y ha hd 0))
  · intro d hd _
    exact ENNReal.ofReal_le_ofReal (value_le hw hi (last_pos hd) ((Canonical.policy B h.1).section d) y d.2)
  · intro d hd
    have hl := per_record hw hi hT ((Canonical.policy B h.1).section d) y hd hz hz1
    refine le_trans ?_ (le_trans (le_add_self : _ ≤ stake i ν (rawWeight (B d) d.2 T) T + _) hl)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [rawTable, raw_same_weight h.1 d.1 (fun j => (past_last hd j).trans ht.1.le)]
    exact le_rfl

theorem to_cost {x e : ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞) (he : 0 ≤ e)
    (h : ENNReal.ofReal (A yStar * x) ≤ ENNReal.ofReal (D yStar) * c + ENNReal.ofReal e) :
    ENNReal.ofReal (b * x - κ * e) ≤ c := by
  have hh := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc, ENNReal.ofReal_ne_top⟩)).mp h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (D_pos yStar).le, ENNReal.toReal_ofReal he] at hh
  have hh' := mul_le_mul_of_nonneg_left hh κ_pos.le
  rw [← mul_assoc, κ_mul_A, mul_add, ← mul_assoc, κ_mul_D, one_mul] at hh'
  exact (ENNReal.ofReal_le_iff_le_toReal hc).mpr (sub_le_iff_le_add.mpr hh')

theorem point_estimate (hw : IsBrownianReal coord W) (hn : Raw P N)
    (hT : 0 ≤ T) (h : allowed (trialLaw (model W 0 y) ρ P) N T B Y) :
    ENNReal.ofReal (lower T) ≤ cost (trialLaw (model W 0 y) ρ P) Y := by
  have ht : 0 ≤ tanh T := by simpa [v] using v_nonneg 0 hT
  have hl := window_sum hw hn (.inl rfl) hT h yStar_pos.le yStar_lt_one.le
  rw [lintegral_v_sq_zero (A_pos yStar_pos.le).le hT, lintegral_err_zero hT,
    ENNReal.ofReal_zero, zero_add] at hl
  exact to_cost h.2.2.2 (add_nonneg (div_nonneg ht zero_le_two)
    (log_nonneg (le_add_of_nonneg_right ht))) hl

theorem gaussian_estimate (hw : IsBrownianReal coord W) (hn : Raw P N)
    (hT : 0 ≤ T) (h : allowed (trialLaw (model W 1 y) ρ P) N T B Y) :
    ENNReal.ofReal (b * T - κ) ≤ cost (trialLaw (model W 1 y) ρ P) Y := by
  have hl := window_sum hw hn (.inr rfl) hT h yStar_pos.le yStar_lt_one.le
  rw [lintegral_v_sq_one (A_pos yStar_pos.le).le hT, lintegral_err_one, add_zero, add_comm] at hl
  simpa only [mul_one] using to_cost h.2.2.2 zero_le_one hl

end CountingBounds.Paper
end
