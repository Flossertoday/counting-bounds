module

public import CountingBounds.Paper.Projection
public import CountingBounds.Paper.Visible
public import CountingBounds.Paper.Axis

@[expose] public section

/-!
# From the projection bound to physical units

Translation and dilation act on the test norm with a known Jacobian.
The same weighted endpoint measure appears at every auxiliary scale.
We first obtain the signed tests strictly below the limiting width.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Real ProbabilityTheory Hidden Hidden.Drivers PairTest Records Direction Set
open scoped ENNReal

variable {μ : Measure Space} {w : Space → ℝ} {t s i : ℝ} {a : ℝ → Plane}
    {W : Measure DriverPath} [IsProbabilityMeasure W]

theorem endpoint_height (hs : 0 < s) (hw : Measurable w) (c : Plane) (t : ℝ) :
    H (imageLaw μ w (endpoint s c t)) = ENNReal.ofReal (√s) * height μ w t :=
  H_dilate hw (place_meas t) hs (Polar.pack c)

theorem endpoint_level (hs : 0 < s) (hw : Measurable w) (c : Plane) (t : ℝ) :
    (H (imageLaw μ w (endpoint s c t))).toReal = √s * level μ w t := by
  rw [endpoint_height hs hw, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sqrt_nonneg _)]
  rfl

theorem click_level (hs : 0 < s) (hw : Measurable w) (a : ℝ → Plane) (t : ℝ) :
    (H (imageLaw μ (struck w (endpoint s (a t) t)) (endpoint s (a t) t))).toReal =
      1/s * (√s * level μ (update a t w) t) := by
  have he : struck w (endpoint s (a t) t) = fun ω => 1/s * update a t w ω := by
    funext ω
    rw [struck, endpoint, center_sq hs, update, rate]
    ring
  have hu : Measurable (update a t w) := hw.mul (rate_meas a t)
  rw [he, H_smul hu (endpoint_meas _ _ _) (by positivity : 0 ≤ 1/s),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/s), endpoint_level hs hu]

theorem finite_height {c : Plane} (hs : 0 < s) (h : Tests μ w (endpoint s c t)) :
    height μ w t ≠ ∞ := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (norm_cap h)
  rw [endpoint_height hs h.1.weight] at hfin
  intro hinf
  rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sqrt_pos.mpr hs)).ne'] at hfin
  exact hfin rfl

theorem physical_cap {c : Plane} (hs : 0 < s) (h : Tests μ w (endpoint s c t)) :
    √s * level μ w t ≤ amount μ w := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (norm_cap h)
  have hp : 0 ≤ amount μ w := integral_nonneg h.1.pos
  rwa [endpoint_level hs h.1.weight, ENNReal.toReal_ofReal hp] at hh

theorem physical_step (hs : 0 < s) (h : Tests μ w (endpoint s (a t) t))
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    s * √s * level μ (update a t w) t + A z * s ^ 2 * amount μ w ≤
      s * (s * √s * level μ w t) + D z * s * amount μ (update a t w) := by
  have hh := single_scale h hz hz1
  rw [click_level hs h.1.weight, endpoint_level hs h.1.weight, energy_eq hs] at hh
  field_simp at hh
  linarith only [mul_le_mul_of_nonneg_left hh hs.le]

theorem available_test (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (ht : 0 ≤ t) (ha : Limited a) (y c : Plane) (r : Record) (hs : s ∈ Ioo 0 (v i t)) :
    Tests (model W i y) (weight a r t) (endpoint s c t) := by
  rcases hi with rfl|rfl
  · have hv : s < tanh t := by simpa [v] using hs.2
    exact test hw hs.1 le_rfl ht
      (cheap_tanh hw (lt_of_lt_of_le (hs.1.trans hv) (tanh_le_time ht)) hs.1 hv) ha y c r
  · have hv : s < 1 := by simpa [v] using hs.2
    exact test hw hs.1 zero_le_one ht (near hw ht (precision hs.1 hv)) ha y c r

end CountingBounds.Paper
end
