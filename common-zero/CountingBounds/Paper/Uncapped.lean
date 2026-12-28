module

public import CountingBounds.Paper.Critical

@[expose] public section

/-!
# True record weights for arbitrary measurable commands

The raw silence factor uses the extended nonnegative integral. A command
of infinite energy produces zero weight for every continuous driver path.
The real exponential formula is used only in the finite-energy branch.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Set Hidden Hidden.Drivers Records
open scoped ENNReal Classical

variable {a : ℝ → Plane}

def rawWeight (a : ℝ → Plane) (r : Record) (t : ℝ) (ω : Space) :=
  (Hidden.Points.weight t (fun _ u => rate a u ω) r).toReal

theorem useful_iff_rate (ha : Measurable a) (t : ℝ) (ω : Space) :
    Polar.useful t a ↔ IntegrableOn (fun u => rate a u ω) (Ioc 0 t) := by
  have h := (Cluster.q_int 0 t ω).const_mul 2
  constructor
  · intro he
    apply Integrable.mono' (h.add (he.2.const_mul 2))
      (measurable_q.comp ((Drivers.paths ω).measurable.sub ha)).aestronglyMeasurable
    refine ae_of_all _ fun u => ?_
    change ‖rate a u ω‖ ≤ 2 * q (signal u ω) + 2 * q (a u)
    rw [Real.norm_eq_abs,abs_of_nonneg (rate_pos _ _ _)]
    exact distance_bound _ _
  · intro he
    refine ⟨ha,Integrable.mono' (h.add (he.const_mul 2))
      (measurable_q.comp ha).aestronglyMeasurable (ae_of_all _ fun u => ?_)⟩
    change ‖q (a u)‖ ≤ 2 * q (signal u ω) + 2 * q (signal u ω - a u)
    rw [Real.norm_eq_abs,abs_of_nonneg (q_nonneg _)]
    simpa only [sub_sub_cancel] using distance_bound (signal u ω) (signal u ω - a u)

/-- The true likelihood uses the observed factors even at isolated times,
but vanishes whenever the accumulated command energy is infinite. -/
theorem raw_weight (ha : Measurable a) (t : ℝ) (r : Record) (ω : Space) :
    Hidden.Points.weight t (fun _ u => rate a u ω) r =
      if Polar.useful t a then ENNReal.ofReal (weight a r t ω) else 0 := by
  rw [Points.weight]
  split
  next he =>
    have hi := (useful_iff_rate ha t ω).mp he
    have ht : Points.total t (fun _ u => rate a u ω) r =
        ENNReal.ofReal (Polar.cost t a ω) :=
      (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => rate_pos _ _ _)).symm
    have hpos : 0 ≤ Polar.cost t a ω := integral_nonneg fun _ => q_nonneg _
    rw [ht,Points.silence,ite_eq_right ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hpos,
      ← score_real]
    rfl
  next he =>
    have ht : Points.total t (fun _ u => rate a u ω) r = ∞ := by
      by_contra hn
      apply he
      apply (useful_iff_rate ha t ω).mpr
      have hm : Measurable (fun u => rate a u ω) :=
        measurable_q.comp ((Drivers.paths ω).measurable.sub ha)
      have hi := integrable_toReal_of_lintegral_ne_top
        (μ := volume.restrict (Ioc 0 t)) hm.ennreal_ofReal.aemeasurable hn
      simpa only [ENNReal.toReal_ofReal (rate_pos _ _ _),IntegrableOn] using hi
    simp [ht,Points.silence]

theorem rawWeight_eq (ha : Measurable a) (r : Record) (t : ℝ) :
    rawWeight a r t = if Polar.useful t a then weight a r t else 0 := by
  funext ω
  by_cases h : Polar.useful t a <;>
    simp [rawWeight,raw_weight ha,h,ENNReal.toReal_ofReal (weight_pos _ _ _ _)]

theorem rawWeight_ofReal (ha : Measurable a) (r : Record) (t : ℝ) (ω : Space) :
    ENNReal.ofReal (rawWeight a r t ω) = Points.weight t (fun _ u => rate a u ω) r := by
  rw [rawWeight_eq ha,raw_weight ha]
  split <;> simp

theorem rawWeight_meas (ha : Measurable a) (r : Record) (t : ℝ) :
    Measurable (rawWeight a r t) := by
  rw [rawWeight_eq ha]
  split
  · exact weight_meas ha _ _
  · exact measurable_const

theorem rawWeight_pos (a : ℝ → Plane) (r : Record) (t : ℝ) (ω : Space) :
    0 ≤ rawWeight a r t ω := ENNReal.toReal_nonneg

theorem rawWeight_le (ha : Measurable a) (r : Record) (t : ℝ) (ω : Space) :
    rawWeight a r t ω ≤ fixed a r ω := by
  rw [rawWeight_eq ha]
  split
  · exact weight_le _ _ _ _
  · exact fixed_pos _ _ _

end CountingBounds.Paper
end

/-!
# Critical tests for records without a command bound

The truncated command eventually agrees at all the finitely many
recorded times. Only the silence integral then varies, and the whole
weight is bounded by the fixed product of the observed rates.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory ProbabilityTheory Filter Hidden Hidden.Drivers Records PairTest
open scoped ENNReal Topology Classical

variable {W : Measure DriverPath} [IsProbabilityMeasure W] {i t : ℝ} {a : ℝ → Plane}

private def truncateCmd (a : ℝ → Plane) (n : ℕ) (u : ℝ) :=
  if q (a u) ≤ n then a u else 0

private theorem truncate_limited (ha : Measurable a) (n : ℕ) : Limited (truncateCmd a n) := by
  refine ⟨Measurable.ite (measurableSet_le (measurable_q.comp ha) measurable_const)
    ha measurable_const,n,fun u => ?_⟩
  rw [truncateCmd]
  split
  · assumption
  · simp [q]

private theorem truncate_eventually (a : ℝ → Plane) (u : ℝ) :
    ∀ᶠ n in atTop, truncateCmd a n u = a u := by
  have h : ∀ᶠ n : ℕ in atTop, q (a u) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  exact h.mono fun n hn => ite_eq_left hn

private theorem fixed_eventually (a : ℝ → Plane) (r : Record) :
    ∀ᶠ n in atTop, fixed (truncateCmd a n) r = fixed a r := by
  filter_upwards [eventually_all.mpr (fun i => truncate_eventually a (r.2 i))] with n hn
  funext ω
  apply Finset.prod_congr rfl
  intro i _
  rw [rate,hn i,rate]

private theorem cost_limit (ha : Polar.useful t a) (ω : Space) :
    Tendsto (fun n => Polar.cost t (truncateCmd a n) ω) atTop (𝓝 (Polar.cost t a ω)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun u => 2*q (signal u ω) + 2*q (a u)) ?_
    (((Cluster.q_int 0 t ω).const_mul 2).add (ha.2.const_mul 2)) ?_ ?_
  · exact fun n => (measurable_q.comp
      ((Drivers.paths ω).measurable.sub (truncate_limited ha.1 n).1)).aestronglyMeasurable
  · refine fun n => ae_of_all _ fun u => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (q_nonneg _)]
    apply (distance_bound _ _).trans
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [truncateCmd]
    split
    · exact le_rfl
    · simpa [q] using q_nonneg (a u)
  · refine ae_of_all _ fun u => tendsto_const_nhds.congr' ?_
    filter_upwards [truncate_eventually a u] with n hn
    rw [hn]

private theorem weight_limit (ha : Polar.useful t a) (r : Record) (ω : Space) :
    Tendsto (fun n => weight (truncateCmd a n) r t ω) atTop (𝓝 (weight a r t ω)) := by
  have he := (cost_limit ha ω).neg.rexp
  refine (he.mul (tendsto_const_nhds (x := fixed a r ω))).congr' ?_
  filter_upwards [fixed_eventually a r] with n hn
  rw [weight,hn]

private theorem fixed_sample (hw : IsBrownianReal coord W) (hv : 0 < v i t)
    (a : ℝ → Plane) (y c : Plane) (r : Record) :
    Sample (model W i y) (fixed a r) (endpoint (v i t) c t) := by
  refine ⟨fixed_meas _ _,endpoint_meas _ _ _,fixed_pos _ _,?_⟩
  have hh : Moments (model W i y) (fun ω => cap (endpoint (v i t) c t ω)) := by
    simp only [cap,endpoint,center_sq hv,div_eq_mul_inv]
    intro p hp
    exact (memLp_const _).add ((rate_mom hw i y (fun _ => c) t p hp).mul_const _)
  exact ((fixed_mom hw i y a r).mul hh).int

theorem useful_tests (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (ht : 0 ≤ t) (hv : 0 < v i t) (ha : Polar.useful t a) (y c : Plane) (r : Record) :
    Tests (model W i y) (weight a r t) (endpoint (v i t) c t) := by
  refine ⟨sample hw i hv ha.1 _ _ _ _,fun φ hφ hp => ?_⟩
  have hn (n : ℕ) := (critical_tests hw hi ht hv (truncate_limited ha.1 n) y c r).2 φ hφ hp
  have hb := (fixed_sample hw hv a y c r).test_int hφ
  refine ge_of_tendsto' (tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℕ))
    (fun ω => |fixed a r ω * φ (endpoint (v i t) c t ω)|) ?_ ?_ hb.abs ?_) hn
  · exact Eventually.of_forall fun n =>
      ((weight_meas (truncate_limited ha.1 n).1 r t).mul
        (hφ.1.comp (endpoint_meas _ _ _))).aestronglyMeasurable
  · filter_upwards [fixed_eventually a r] with n he
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (weight_pos _ _ _ _),
      abs_of_nonneg (fixed_pos _ _ _)]
    exact mul_le_mul_of_nonneg_right ((weight_le _ _ _ _).trans_eq (congrFun he ω))
      (abs_nonneg _)
  · exact ae_of_all _ fun ω => (weight_limit ha r ω).mul tendsto_const_nhds

/-- With the raw likelihood the test holds even when the record has zero
weight due to infinite energy, with no hypothesis on counterfactual commands. -/
theorem raw_tests (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (ht : 0 ≤ t) (hv : 0 < v i t) (ha : Measurable a) (y c : Plane) (r : Record) :
    Tests (model W i y) (rawWeight a r t) (endpoint (v i t) c t) := by
  rw [rawWeight_eq ha]
  split
  next he => exact useful_tests hw hi ht hv he y c r
  next =>
    refine ⟨⟨measurable_const,endpoint_meas _ _ _,fun _ => le_rfl,by simp⟩,?_⟩
    intro φ _ _
    simp

end CountingBounds.Paper
end
