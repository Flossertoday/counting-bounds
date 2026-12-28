module

public import CountingBounds.Paper.Uncapped

@[expose] public section

/-!
# All finite moments of the integrated squared Brownian displacement

Resetting the starting point preserves both Brownian drivers. The exponential
moment of the zero-start energy bounds the moment-generating function on a
neighborhood of zero, independently of the prior.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory ProbabilityTheory Hidden Hidden.Drivers Early Cluster
open scoped ENNReal

theorem area_mom {W : Measure DriverPath} [IsProbabilityMeasure W]
    {p : Measure Plane} [IsProbabilityMeasure p] {t : ℝ}
    (hw : IsBrownianReal coord W) (ht : 0 < t) :
    Records.Moments (source p W) (fun ω => areaQ 0 t (0, ω.2)) := by
  let reset : Space → Space := Prod.map (fun _ => (0 : Plane)) id
  have hm : Measurable reset := measurable_const.prodMk measurable_snd
  have hl : (source p W).map reset = zeroLaw W := by
    unfold reset source
    rw [← Measure.map_prod_map _ _ measurable_const measurable_id, Measure.map_id,
      Measure.map_const, measure_univ, one_smul]
  have hi : 0 ∈ interior (integrableExpSet (areaQ 0 t) (zeroLaw W)) := by
    refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Iio_mem_nhds (show 0 < (t * (2 * t))⁻¹ by positivity)) ?_)
    intro s hs
    change s < (t * (2 * t))⁻¹ at hs
    refine ⟨(measurable_const.mul (mean_meas t)).exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr ?_⟩
    refine lt_of_le_of_lt (lintegral_mono ?_) ((radial_average hw ht).trans_lt (by finiteness))
    intro ω
    apply ex_mono
    rw [div_eq_mul_inv, mul_comm s]
    exact mul_le_mul_of_nonneg_left hs.le (areaQ_nonneg _ _ _)
  intro r hr
  change MemLp (areaQ 0 t ∘ reset) r (source p W)
  rw [← memLp_map_measure_iff (mean_meas t).aestronglyMeasurable hm.aemeasurable, hl,
    ← ENNReal.coe_toNNReal hr]
  exact memLp_of_mem_interior_integrableExpSet hi _

end CountingBounds.Paper
end

/-!
# Fixed records under an arbitrary prior

The integrated intensity `E` controls the squared starting position
up to the command energy and the energy of the zero-start path. Each
recorded rate and the endpoint test contribute a factor `1 + E` times
a function with all moments. Silence absorbs the resulting polynomial.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory ProbabilityTheory Real Set Hidden Hidden.Drivers Records PairTest
open scoped ENNReal Classical

variable {W : Measure DriverPath} [IsProbabilityMeasure W]
  {p : Measure Plane} [IsProbabilityMeasure p] {s t : ℝ} {a : ℝ → Plane}

private theorem zero_rate_mom (hw : IsBrownianReal coord W) (b : ℝ → Plane) (u : ℝ) :
    Moments (source p W) (fun ω => rate b u (0,ω.2)) := by
  intro k hk
  have h := rate_mom hw 0 0 b u k hk
  rw [model,Direction.fixed_start,source,Measure.dirac_prod,
    memLp_map_measure_iff (rate_meas b u).aestronglyMeasurable
      measurable_prodMk_left.aemeasurable] at h
  exact h.comp_snd p

private theorem initial_bound (ht : 0 < t) (ha : Polar.useful t a) (ω : Space) :
    t * q ω.1 ≤ 2 * Polar.cost t a ω +
      (4 * Cluster.areaQ 0 t (0,ω.2) + 4 * Polar.paid t a) := by
  have hi := (useful_iff_rate ha.1 t ω).mp ha
  have hj := Cluster.q_int 0 t (0,ω.2)
  have hk : IntegrableOn (fun u => 4 * q (signal u (0,ω.2)) + 4 * q (a u)) (Ioc 0 t) :=
    (hj.const_mul 4).add (ha.2.const_mul 4)
  have h (u : ℝ) : q ω.1 ≤ 2 * rate a u ω +
      (4 * q (signal u (0,ω.2)) + 4 * q (a u)) := by
    have hd := distance_bound (signal u ω - a u) (signal u (0,ω.2) - a u)
    rw [sub_sub_sub_cancel_right,show signal u ω - signal u (0,ω.2) = ω.1 by
      simp [signal]] at hd
    unfold rate
    linarith only [hd,distance_bound (signal u (0,ω.2)) (a u)]
  have he := integral_mono (integrable_const _) ((hi.const_mul 2).add hk) h
  change (∫ _ in Ioc 0 t, q ω.1) ≤ ∫ u in Ioc 0 t, 2 * rate a u ω +
    (4 * q (signal u (0,ω.2)) + 4 * q (a u)) at he
  rw [setIntegral_const,Real.volume_real_Ioc_of_le ht.le,sub_zero,smul_eq_mul,
    integral_add (hi.const_mul 2) hk,integral_add (hj.const_mul 4) (ha.2.const_mul 4),
    integral_const_mul,integral_const_mul,integral_const_mul] at he
  exact he

private theorem absorb_cost {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    exp (-x) * (1+x)^n ≤ exp 1 * n.factorial := by
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp (1+x) (by positivity) n)
  apply (mul_le_mul_of_nonneg_left h (exp_pos (-x)).le).trans_eq
  rw [←mul_assoc,←exp_add,show -x + (1+x) = 1 by ring]

private def majorant (t : ℝ) (a b : ℝ → Plane) (u : ℝ) (ω : Space) :=
  2 * rate b u (0,ω.2) +
    (4 + 8 * Cluster.areaQ 0 t (0,ω.2) + 8 * Polar.paid t a) * t⁻¹

private theorem rate_bound (ht : 0 < t) (ha : Polar.useful t a) (b : ℝ → Plane)
    (u : ℝ) (ω : Space) :
    rate b u ω ≤ (1 + Polar.cost t a ω) * majorant t a b u ω := by
  have he : 0 ≤ Polar.cost t a ω := integral_nonneg fun _ => q_nonneg _
  have hd : rate b u ω ≤ 2 * rate b u (0,ω.2) + 2 * q ω.1 := by
    have h := distance_reverse (signal u ω - b u) ω.1
    rw [sub_right_comm,show signal u ω - ω.1 = signal u (0,ω.2) by simp [signal]] at h
    exact h
  unfold majorant
  rw [mul_add,←mul_assoc _ _ t⁻¹,←div_eq_mul_inv]
  apply hd.trans
  refine add_le_add (le_mul_of_one_le_left (mul_nonneg (by norm_num) (rate_pos _ _ _))
    (le_add_of_nonneg_right he)) ((le_div_iff₀ ht).mpr ?_)
  have hj := Cluster.areaQ_nonneg 0 t (0,ω.2)
  have hp : 0 ≤ Polar.paid t a := integral_nonneg fun _ => q_nonneg _
  nlinarith only [initial_bound ht ha ω,mul_nonneg he hj,mul_nonneg he hp]

private theorem record_bound (ht : 0 < t) (hs : 0 < s) (ha : Polar.useful t a)
    (c : Plane) (r : Record) (ω : Space) :
    weight a r t ω * cap (endpoint s c t ω) ≤
      (exp 1 * (r.1+1).factorial) * ((∏ i, majorant t a a (r.2 i) ω) *
        (1 + majorant t a (fun _ => c) t ω * s⁻¹)) := by
  have he : 0 ≤ Polar.cost t a ω := integral_nonneg fun _ => q_nonneg _
  have hf := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => rate_pos a (r.2 i) ω) (fun i _ => rate_bound ht ha a (r.2 i) ω)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hf
  have hc : cap (endpoint s c t ω) ≤
      (1 + Polar.cost t a ω) * (1 + majorant t a (fun _ => c) t ω * s⁻¹) := by
    rw [cap,endpoint,center_sq hs,div_eq_mul_inv,mul_add,mul_one,←mul_assoc]
    exact add_le_add (le_add_of_nonneg_right he)
      (mul_le_mul_of_nonneg_right (rate_bound ht ha (fun _ => c) t ω) (by positivity))
  have hk := mul_le_mul hf hc (cap_pos _) ((fixed_pos a r ω).trans hf)
  rw [mul_mul_mul_comm,←pow_succ] at hk
  rw [weight,mul_assoc]
  apply (mul_le_mul_of_nonneg_left hk (exp_pos _).le).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (absorb_cost he _)
    (nonneg_of_mul_nonneg_right ((mul_nonneg (fixed_pos a r ω) (cap_pos _)).trans hk)
      (by positivity))

/-- The raw record weight controls quadratic growth at the endpoint even
when the prior has no moments. -/
theorem prior_finite (hw : IsBrownianReal coord W) (ht : 0 < t) (hs : 0 < s)
    (ha : Measurable a) (c : Plane) (r : Record)
    (harea : Moments (source p W) (fun ω => Cluster.areaQ 0 t (0,ω.2))) :
    Integrable (fun ω => rawWeight a r t ω * cap (endpoint s c t ω)) (source p W) := by
  rw [rawWeight_eq ha]
  split
  next hu =>
    have hb (b : ℝ → Plane) (u : ℝ) : Moments (source p W) (majorant t a b u) := by
      intro k hk
      exact ((zero_rate_mom hw b u k hk).const_mul _).add
        ((((memLp_const _).add ((harea k hk).const_mul _)).add (memLp_const _)).mul_const _)
    have hf := Moments.prod Finset.univ (fun i => majorant t a a (r.2 i))
      (fun i => hb a (r.2 i))
    have hc : Moments (source p W)
        (fun ω => 1 + majorant t a (fun _ => c) t ω * s⁻¹) :=
      fun k hk => (memLp_const _).add ((hb (fun _ => c) t k hk).mul_const _)
    apply Integrable.mono' ((hf.mul hc).int.const_mul (exp 1 * (r.1+1).factorial))
      ((weight_meas ha r t).mul (cap_meas.comp (endpoint_meas s c t))).aestronglyMeasurable
    refine ae_of_all _ fun ω => ?_
    change ‖weight a r t ω * cap (endpoint s c t ω)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos _ _ _ _) (cap_pos _))]
    exact record_bound ht hs hu c r ω
  next => simp

end CountingBounds.Paper
end

/-!
# Critical endpoint tests for arbitrary initial laws

Fubini reduces each signed test to the point-start inequality at every
initial position. The same decomposition on measurable null sets gives
absolute continuity of the endpoint law.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory ProbabilityTheory Hidden Hidden.Drivers Records PairTest

variable {W : Measure DriverPath} [IsProbabilityMeasure W]

theorem mixed_tests {p : Measure Plane} [IsProbabilityMeasure p] {t : ℝ} {a : ℝ → Plane}
    (hw : IsBrownianReal coord W) (ht : 0 < t) (ha : Measurable a) (c : Plane) (r : Record)
    (hfin : Integrable (fun ω => rawWeight a r t ω * cap (endpoint (v 0 t) c t ω))
      (source p W)) :
    Tests (source p W) (rawWeight a r t) (endpoint (v 0 t) c t) := by
  have hs : Sample (source p W) (rawWeight a r t) (endpoint (v 0 t) c t) :=
    ⟨rawWeight_meas ha _ _,endpoint_meas _ _ _,rawWeight_pos _ _ _,hfin⟩
  refine ⟨hs,fun φ hφ hp => ?_⟩
  rw [source,integral_prod _ (hs.test_int hφ)]
  refine integral_nonneg fun y => ?_
  have hv : 0 < v 0 t := v_pos ht.le (.inl ht)
  have hy := raw_tests hw (.inl rfl) ht.le hv ha y c r
  have h := hy.2 φ hφ hp
  rw [model,source,integral_prod _ (hy.1.test_int hφ),Direction.fixed_start,integral_dirac] at h
  exact h

theorem mixed_ac {p : Measure Plane} [IsProbabilityMeasure p] {t : ℝ}
    (hw : IsBrownianReal coord W) (ht : 0 < t) (c : Plane) :
    (source p W).map (endpoint (v 0 t) c t) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hzero => ?_
  have hm := endpoint_meas (v 0 t) c t
  rw [Measure.map_apply hm hA,source,Measure.prod_apply (hm hA)]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
  have hv : 0 < v 0 t := v_pos ht.le (.inl ht)
  have h := endpoint_ac hw (.inl rfl) hv y c hzero
  rw [Measure.map_apply hm hA,model,source,Measure.prod_apply (hm hA),
    Direction.fixed_start,lintegral_dirac] at h
  exact h

end CountingBounds.Paper
end
