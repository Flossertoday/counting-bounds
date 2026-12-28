module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The deterministic scale and its time integrals (page 5)

The point start has label zero and the standard Gaussian has label one.
The exponential in the price factor accounts for the decay during silence.
-/

noncomputable section
namespace CountingBounds.Paper

open MeasureTheory Set

def v (i t : ℝ) : ℝ := if i = 0 then Real.tanh t else 1

def err (i t : ℝ) : ℝ := (1 - v i t) * (3 + v i t) / 2

def priceFactor (i t : ℝ) : ℝ := Real.exp (-t) * (v i t * Real.sqrt (v i t))

def priceSlope (i t : ℝ) : ℝ :=
  Real.exp (-t) * Real.sqrt (v i t) * (3 / 2 * (1 - v i t ^ 2) - v i t)

variable {i t a T : ℝ}

theorem v_pos (ht : 0 ≤ t) (h : 0 < t ∨ i ≠ 0) : 0 < v i t := by
  by_cases hi : i = 0
  · rw [v, ite_eq_left hi, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (ht.lt_of_ne (h.resolve_right (not_not.mpr hi)).ne))
      (Real.cosh_pos t)
  · simp [v, hi]

theorem v_nonneg (i : ℝ) (ht : 0 ≤ t) : 0 ≤ v i t := by
  rcases ht.eq_or_lt with rfl | h
  · simp [v]
    split <;> simp
  · exact (v_pos ht (.inl h)).le

theorem v_le_one (i t : ℝ) : v i t ≤ 1 := by
  unfold v
  split
  · exact (Real.tanh_lt_one t).le
  · exact le_rfl

theorem err_nonneg (i : ℝ) (ht : 0 ≤ t) : 0 ≤ err i t :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (v_le_one i t))
    (add_nonneg (by norm_num) (v_nonneg i ht))) (by norm_num)

theorem priceFactor_nonneg (i t : ℝ) : 0 ≤ priceFactor i t := by
  unfold priceFactor
  rcases le_total 0 (v i t) with h | h
  · positivity
  · simp [Real.sqrt_eq_zero_of_nonpos h]

theorem hasDerivAt_v (i t : ℝ) : HasDerivAt (v i) (1 - v i t ^ 2) t := by
  by_cases hi : i = 0
  · have hc := (Real.cosh_pos t).ne'
    rw [show v i = fun x => Real.sinh x / Real.cosh x by
      funext x; simp [v, hi, Real.tanh_eq_sinh_div_cosh]]
    refine ((Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) hc).congr_deriv ?_
    field_simp
  · simpa [show v i = fun _ => 1 by funext x; simp [v, hi]] using hasDerivAt_const t (1 : ℝ)

theorem continuous_v (i : ℝ) : Continuous (v i) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_v i t).continuousAt

theorem continuous_err (i : ℝ) : Continuous (err i) :=
  ((continuous_const.sub (continuous_v i)).mul
    (continuous_const.add (continuous_v i))).div_const _

theorem continuous_priceFactor (i : ℝ) : Continuous (priceFactor i) :=
  (Real.continuous_exp.comp continuous_id.neg).mul ((continuous_v i).mul (continuous_v i).sqrt)

theorem continuous_priceSlope (i : ℝ) : Continuous (priceSlope i) :=
  ((Real.continuous_exp.comp continuous_id.neg).mul (continuous_v i).sqrt).mul
    ((continuous_const.mul (continuous_const.sub ((continuous_v i).pow 2))).sub (continuous_v i))

theorem hasDerivAt_priceFactor (hv : 0 < v i t) :
    HasDerivAt (priceFactor i) (priceSlope i t) t := by
  have h := hasDerivAt_v i t
  have div (d : ℝ) : v i t * (d / (2 * Real.sqrt (v i t))) = d * Real.sqrt (v i t) / 2 := by
    have hs := (Real.sqrt_pos.mpr hv).ne'
    field_simp
    rw [Real.sq_sqrt hv.le, mul_comm]
  refine (((hasDerivAt_id' t).neg.exp).mul (h.mul (h.sqrt hv.ne'))).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.neg_apply, priceSlope, div]
  ring

private theorem lintegral_clock {f F : ℝ → ℝ} (hT : 0 ≤ T) (hc : Continuous f)
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t) (hd : ∀ t, 0 ≤ t → HasDerivAt F (f t) t) :
    (∫⁻ t in Ioc 0 T, ENNReal.ofReal (f t)) = ENNReal.ofReal (F T - F 0) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hn t ht.1.le
  have hd' : ∀ t ∈ uIcc 0 T, HasDerivAt F (f t) t := by
    rw [uIcc_of_le hT]
    exact fun t ht => hd t ht.1
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc (μ := volume)) hnn,
    ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (hc.intervalIntegrable _ _)]

theorem lintegral_v_sq_zero (ha : 0 ≤ a) (hT : 0 ≤ T) :
    (∫⁻ t in Ioc 0 T, ENNReal.ofReal (a * v 0 t ^ 2)) =
      ENNReal.ofReal (a * (T - Real.tanh T)) := by
  have hd (t : ℝ) (_ht : 0 ≤ t) :
      HasDerivAt (fun t => a * (t - v 0 t)) (a * v 0 t ^ 2) t := by
    refine (((hasDerivAt_id' t).sub (hasDerivAt_v 0 t)).const_mul a).congr_deriv ?_
    ring
  simpa [v] using lintegral_clock hT (continuous_const.mul ((continuous_v 0).pow 2))
    (fun _ _ => mul_nonneg ha (sq_nonneg _)) hd

theorem lintegral_err_zero (hT : 0 ≤ T) :
    (∫⁻ t in Ioc 0 T, ENNReal.ofReal (err 0 t)) =
      ENNReal.ofReal (Real.tanh T / 2 + Real.log (1 + Real.tanh T)) := by
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun t => v 0 t / 2 + Real.log (1 + v 0 t)) (err 0 t) t := by
    have h := hasDerivAt_v 0 t
    have hp : 0 < 1 + v 0 t := add_pos_of_pos_of_nonneg one_pos (v_nonneg 0 ht)
    refine ((h.div_const 2).add ((h.const_add 1).log hp.ne')).congr_deriv ?_
    unfold err
    field_simp
    ring
  simpa [v] using lintegral_clock hT (continuous_err 0) (fun _ ht => err_nonneg 0 ht) hd

theorem lintegral_v_sq_one (ha : 0 ≤ a) (hT : 0 ≤ T) :
    (∫⁻ t in Ioc 0 T, ENNReal.ofReal (a * v 1 t ^ 2)) = ENNReal.ofReal (a * T) := by
  have hd (t : ℝ) (_ht : 0 ≤ t) : HasDerivAt (fun t => a * t) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  simpa [v] using lintegral_clock hT continuous_const (fun _ _ => ha) hd

theorem lintegral_err_one (T : ℝ) :
    (∫⁻ t in Ioc 0 T, ENNReal.ofReal (err 1 t)) = 0 := by
  simp [err, v]

end CountingBounds.Paper
end
