module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import CountingBounds.Paper.Physical

@[expose] public section

/-!
# Approaching a measurable test by strict dilations

The dilation sequence may depend on the test. Approximate the test on
growing balls by continuous functions with summable integral errors.
Pullback by any dilation of factor at least one decreases these errors.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Filter Metric PairTest
open scoped ENNReal Topology

private theorem dilation_error {f : ℕ → ℂ → ℝ} (hf : ∀ n, Measurable (f n))
    (hi : ∀ n, (∫⁻ z, ‖f n z‖ₑ) ≤ (2⁻¹ : ℝ≥0∞)^n)
    {r : ℕ → ℝ} (hr : ∀ n, 1 ≤ r n) :
    ∀ᵐ z : ℂ, Tendsto (fun n => f n (r n • z)) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (fun z : ℂ => ‖f n (r n • z)‖ₑ) :=
    ((hf n).comp (measurable_const_smul (r n))).eNorm
  have hb (n : ℕ) : (∫⁻ z : ℂ, ‖f n (r n • z)‖ₑ) ≤ (2⁻¹ : ℝ≥0∞)^n := by
    have hp := zero_lt_one.trans_le (hr n)
    rw [← lintegral_map (hf n).eNorm (measurable_const_smul (r n)),
      Measure.map_addHaar_smul _ hp.ne',lintegral_smul_measure,smul_eq_mul,
      Complex.finrank_real_complex,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    refine le_trans ?_ (hi n)
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr
      (inv_le_one_of_one_le₀ (one_le_pow₀ (hr n))))
  have hfin := ne_top_of_le_ne_top (show (∑' n : ℕ, (2⁻¹ : ℝ≥0∞)^n) ≠ ∞ by simp)
    (tsum_le_tsum hb)
  rw [← lintegral_tsum (fun n => (hm n).aemeasurable)] at hfin
  filter_upwards [ae_lt_top (Measurable.tsum hm) hfin] with z hz
  exact tendsto_zero_iff_eNorm_tendsto_zero.mpr
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne)

private theorem close_dilation {g : ℂ → ℝ} (hg : UniformContinuous g) (n : ℕ) :
    ∃ r : ℝ, (1 < r ∧ r ≤ 2) ∧
      ∀ z : ℂ, ‖z‖ ≤ n → ‖g (r • z) - g z‖ ≤ 1/((n:ℝ)+1) := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp hg (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨a,ha,hb⟩ := exists_between (show 0 < min 1 (δ/((n:ℝ)+1)) by positivity)
  obtain ⟨ha₁,haδ⟩ := lt_min_iff.mp hb
  refine ⟨1+a,⟨by linarith,by linarith⟩,fun z hz => ?_⟩
  rw [← dist_eq_norm]
  refine le_of_lt (hu ?_)
  rw [dist_eq_norm,add_smul,one_smul,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left (by linarith : ‖z‖ ≤ (n:ℝ)+1) ha.le).trans_lt
    ((lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp haδ)

/-- Almost-everywhere recovery of an arbitrary quadratic-growth Borel test. -/
theorem test_dilations {φ : ℂ → ℝ} (hφ : small φ) :
    ∃ r : ℕ → ℝ, (∀ n, 1 < r n ∧ r n ≤ 2) ∧
      ∀ᵐ z : ℂ, Tendsto (fun n => φ (r n • z)) atTop (𝓝 (φ z)) := by
  obtain ⟨hm,C,hC⟩ := hφ
  let f := fun n : ℕ => (closedBall (0:ℂ) n).indicator φ
  have hf (n : ℕ) : Integrable (f n) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    have hi : IntegrableOn (fun z => C * cap z) (closedBall (0:ℂ) n) volume :=
      (continuous_const.mul cap_cont).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    apply hi.mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC z
  choose g hg he hc _ using fun n => (hf n).exists_hasCompactSupport_lintegral_sub_le
    (show (2⁻¹ : ℝ≥0∞)^n ≠ 0 from pow_ne_zero n (by simp))
  choose r hr hd using fun n => close_dilation ((hg n).uniformContinuous_of_continuous (hc n)) n
  have hme (n : ℕ) : Measurable (fun z => f n z - g n z) :=
    (hm.indicator measurableSet_closedBall).sub (hc n).measurable
  have h₀ := dilation_error hme he (r := fun _ => 1) (fun _ => le_rfl)
  simp only [one_smul] at h₀
  refine ⟨r,hr,?_⟩
  filter_upwards [h₀,dilation_error hme he (r := r) (fun n => (hr n).1.le)] with z hz hu
  have hh : ∀ᶠ n : ℕ in atTop, 2*‖z‖ ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have ht : Tendsto (fun n => g n (r n • z) - g n z) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat)
    filter_upwards [hh] with n hn using hd n z (by linarith [norm_nonneg z])
  have hl := (((hu.add ht).sub hz).add (tendsto_const_nhds (x := φ z)))
  rw [zero_add,sub_zero,zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [hh] with n hn
  have hz₁ : z ∈ closedBall (0:ℂ) n := by
    rw [mem_closedBall,dist_zero_right]; linarith [norm_nonneg z]
  have hz₂ : r n • z ∈ closedBall (0:ℂ) n := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans (hr n).1)]
    exact (mul_le_mul_of_nonneg_right (hr n).2 (norm_nonneg z)).trans hn
  simp only [f,Set.indicator_of_mem hz₁,Set.indicator_of_mem hz₂]
  ring

end CountingBounds.Paper
end

/-!
# Polynomial tests at the exact Gaussian width

No continuity of the test is assumed. The endpoint law is absolutely
continuous at positive width, so test-dependent dilations suffice to
pass all the signed inequalities to the critical scale.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory ProbabilityTheory Filter Hidden Hidden.Drivers Records PairTest
open scoped ENNReal Topology

theorem tests_of_dilations {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℝ} {x : Ω → ℂ} (hs : Sample μ w x) (ha : μ.map x ≪ volume)
    (hd : ∀ r : ℝ, 1 < r → Tests μ w (fun ω => r • x ω)) : Tests μ w x := by
  refine ⟨hs,fun φ hφ hp => ?_⟩
  obtain ⟨r,hr,ht⟩ := test_dilations hφ
  have hn (n : ℕ) := (hd (r n) (hr n).1).2 φ hφ hp
  have hx := ae_of_ae_map hs.coord.aemeasurable (ha.ae_le ht)
  obtain ⟨hm,C,hC⟩ := hφ
  have hbound (n : ℕ) (z : ℂ) : |φ (r n • z)| ≤ |C| * 4 * cap z := by
    have hc : cap (r n • z) ≤ 4 * cap z := by
      rw [cap,cap,size,size,norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans (hr n).1),
        mul_pow]
      have hsq : (r n)^2 ≤ 4 := by nlinarith [(hr n).1,(hr n).2]
      linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖z‖)]
    rw [mul_assoc]
    exact (hC _).trans (mul_le_mul (le_abs_self C) hc (cap_pos _) (abs_nonneg _))
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence
    (fun ω => |C| * 4 * (w ω * cap (x ω))) ?_ (hs.finite.const_mul _) ?_ ?_) hn
  · exact fun n => (hs.weight.mul (hm.comp (hs.coord.const_smul (r n)))).aestronglyMeasurable
  · intro n
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hs.pos ω),mul_left_comm (|C| * 4)]
    exact mul_le_mul_of_nonneg_left (hbound n _) (hs.pos ω)
  · filter_upwards [hx] with ω hω using tendsto_const_nhds.mul hω

variable {W : Measure DriverPath} [IsProbabilityMeasure W] {i t : ℝ} {a : ℝ → Plane}

theorem endpoint_ac (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (hv : 0 < v i t) (y c : Plane) :
    (model W i y).map (endpoint (v i t) c t) ≪ volume := by
  have ha : (model W i y).map (place t) ≪ volume := by
    simpa only [imageLaw,ENNReal.ofReal_one,withDensity_const,one_smul] using
      image_ac hw hi y hv (fun _ => 1)
  let d := (Real.sqrt (v i t))⁻¹
  have hd : 0 < d := inv_pos.mpr (Real.sqrt_pos.mpr hv)
  have hp := measurePreserving_sub_right (volume : Measure ℂ) (Polar.pack c)
  have hb := ha.map hp.measurable
  rw [hp.map_eq] at hb
  have hc := hb.map (measurable_const_smul d)
  rw [Measure.map_addHaar_smul (volume : Measure ℂ) hd.ne',
    Measure.map_map hp.measurable (place_meas _),
    Measure.map_map (measurable_const_smul d) (hp.measurable.comp (place_meas _))] at hc
  have he : endpoint (v i t) c t =
      (fun z : ℂ => d • (z - Polar.pack c)) ∘ place t := by
    funext ω
    simp only [endpoint,Direction.center,Polar.pack_sub,Function.comp_apply,place,d,
      Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]
  rw [he]
  exact hc.trans Measure.smul_absolutelyContinuous

/-- Both starts obey the full signed polynomial tests at the critical width. -/
theorem critical_tests (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (ht : 0 ≤ t) (hv : 0 < v i t) (ha : Limited a) (y c : Plane) (r : Record) :
    Tests (model W i y) (weight a r t) (endpoint (v i t) c t) := by
  refine tests_of_dilations (sample hw i hv ha.1 _ _ _ _) (endpoint_ac hw hi hv y c) ?_
  intro d hd
  have hd' := zero_lt_one.trans hd
  have he : endpoint (v i t/d^2) c t = fun ω => d • endpoint (v i t) c t ω := by
    funext ω
    rw [endpoint,endpoint,Direction.center,Direction.center,Real.sqrt_div hv.le,
      Real.sqrt_sq hd'.le,Complex.ofReal_div,Complex.real_smul,div_div_eq_mul_div,
      mul_comm _ (d:ℂ),mul_div_assoc]
  rw [← he]
  exact available_test hw hi ht ha y c r ⟨by positivity, div_lt_self hv (by nlinarith)⟩

end CountingBounds.Paper
end
