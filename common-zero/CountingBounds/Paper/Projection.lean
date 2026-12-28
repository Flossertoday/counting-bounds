module

public import CountingBounds.Paper.Lift
public import CountingBounds.Paper.Dilate

@[expose] public section

/-!
# The single-coordinate test yields the two-copy norm deficit

For the upper bound after a click we first bound every test by the same
nonnegative square root and only then take the supremum.
-/

noncomputable section
namespace CountingBounds.Paper
open Real MeasureTheory PairTest
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℝ} {x : Ω → ℂ} {φ : ℂ → ℝ≥0∞}

def peak (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) :=
  ∫ ω, w ω * (2 * exp (-size (x ω))) ∂μ

def deficit (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) :=
  ∫ ω, w ω * (4 * size (x ω) * exp (-size (x ω))) ∂μ

def struck (w : Ω → ℝ) (x : Ω → ℂ) (ω : Ω) := w ω * size (x ω)

theorem Test.pairing (hφ : Test φ) (hw : Measurable w) (hn : ∀ ω, 0 ≤ w ω)
    (hx : Measurable x) (hi : Integrable (fun ω => w ω * (φ (x ω)).toReal) μ) :
    (∫⁻ z, φ z ∂imageLaw μ w x) = ENNReal.ofReal (∫ ω, w ω * (φ (x ω)).toReal ∂μ) := by
  obtain ⟨C,hC,hb⟩ := hφ.2.1
  rw [imageLaw_test hw hx hφ.1, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun ω => mul_nonneg (hn ω) ENNReal.toReal_nonneg)]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_mul (hn ω), ENNReal.ofReal_toReal (ne_top_of_le_ne_top hC (hb _))]

theorem norm_cap (h : Tests μ w x) :
    H (imageLaw μ w x) ≤ ENNReal.ofReal (amount μ w) := by
  apply H_le
  intro φ hφ
  rw [hφ.pairing h.1.weight h.1.pos h.1.coord (h.1.test_int hφ.small_value)]
  exact ENNReal.ofReal_le_ofReal (lift_test_le h hφ)

theorem gaussian_test : Test (fun z => ENNReal.ofReal (2 * exp (-size z))) := by
  refine ⟨by fun_prop, ⟨2, by norm_num, fun z => ?_⟩, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (neg_nonpos.mpr (size_pos z)))
      (show (0:ℝ) ≤ 2 by norm_num)
    simpa using ENNReal.ofReal_le_ofReal h
  · have he (z : ℂ) : ENNReal.ofReal (2 * exp (-size z)) ^ 2 =
        ENNReal.ofReal 4 * (Polar.mag z ^ 0 * Polar.density (1/2) z) := by
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, sq (exp _), ← exp_add,
        pow_zero, one_mul, Polar.density, Hidden.ex, ← ENNReal.ofReal_mul (by norm_num), size]
      congr 1
      ring_nf
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      Polar.radial (by norm_num : (0:ℝ) < 1/2), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    norm_num
    linarith

theorem peak_le (h : Tests μ w x) : peak μ w x ≤ (H (imageLaw μ w x)).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (norm_cap h))).mp
  have he (z : ℂ) : (ENNReal.ofReal (2 * exp (-size z))).toReal = 2 * exp (-size z) :=
    ENNReal.toReal_ofReal (by positivity)
  have hh := test_le_H (imageLaw μ w x) gaussian_test
  rw [gaussian_test.pairing h.1.weight h.1.pos h.1.coord
    (h.1.test_int gaussian_test.small_value)] at hh
  simpa only [peak,he] using hh

theorem click_estimate (h : Tests μ w x) :
    H (imageLaw μ (struck w x) x) ≤ ENNReal.ofReal
      (√(energy μ w x ^ 2 - deficit μ w x ^ 2 / 2)) := by
  have hw : Measurable (struck w x) := h.1.weight.mul (size_meas.comp h.1.coord)
  have hn : ∀ ω, 0 ≤ struck w x ω := fun ω => mul_nonneg (h.1.pos ω) (size_pos _)
  apply H_le
  intro φ hφ
  have hi : Integrable (fun ω => struck w x ω * (φ (x ω)).toReal) μ := by
    simpa only [struck,mul_assoc] using h.1.test_int hφ.small_click
  rw [hφ.pairing hw hn h.1.coord hi]
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt_of_sq_le
  simp only [struck, mul_assoc]
  exact le_sub_iff_add_le.mpr (lift_click h hφ)

/-- The loss from erasing both endpoint coordinates. The formula includes
zero mass and the unnormalised norm immediately after the click. -/
theorem projection_loss (h : Tests μ w x) :
    (H (imageLaw μ (struck w x) x)).toReal ^ 2 + deficit μ w x ^ 2 / 2 ≤
      energy μ w x ^ 2 := by
  have h0 : 0 ≤ energy μ w x ^ 2 - deficit μ w x ^ 2 / 2 :=
    sub_nonneg.mpr ((le_add_of_nonneg_left (sq_nonneg _)).trans (lift_click h gaussian_test))
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (click_estimate h)
  rw [ENNReal.toReal_ofReal (sqrt_nonneg _)] at hb
  have hu := pow_le_pow_left₀ ENNReal.toReal_nonneg hb 2
  rw [sq_sqrt h0] at hu
  exact le_sub_iff_add_le.mp hu

theorem click_cap (h : Tests μ w x) :
    H (imageLaw μ (struck w x) x) ≤ ENNReal.ofReal (energy μ w x) := by
  refine (click_estimate h).trans (ENNReal.ofReal_le_ofReal ?_)
  exact Real.sqrt_le_iff.mpr ⟨integral_nonneg fun ω => mul_nonneg (h.1.pos ω) (size_pos _),
    sub_le_self _ (by positivity)⟩

/-- Equation (10) as a statement about weighted measures. -/
theorem single_scale {y : ℝ} (h : Tests μ w x) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    (H (imageLaw μ (struck w x) x)).toReal - (H (imageLaw μ w x)).toReal ≤
      D y * energy μ w x - A y * amount μ w :=
  scalar_bound (integral_nonneg fun ω => mul_nonneg (h.1.pos ω) (size_pos _))
    (peak_le h) (lift_support h hy hy1) (projection_loss h)

end CountingBounds.Paper
end
