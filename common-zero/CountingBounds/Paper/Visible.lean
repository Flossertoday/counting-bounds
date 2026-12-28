module

public import CountingBounds.Paper.Dilate
public import CountingBounds.Paper.Clock
public import CountingBounds.Evolution.Mass

@[expose] public section

/-!
# The physical endpoint and its unnormalised measure

The coordinate stays in the original plane, independently of the probe.
This is important when comparing two different times along a silent gap.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory ProbabilityTheory Hidden Hidden.Drivers Records
open scoped ENNReal

def place (t : ℝ) (ω : Space) := Polar.pack (signal t ω)

@[fun_prop] theorem place_meas (t : ℝ) : Measurable (place t) :=
  Polar.pack_meas.comp (Cluster.read_signal _)

/-- The dual norm of the unnormalised terminal measure. -/
def height (μ : Measure Space) (w : Space → ℝ) (t : ℝ) :=
  H (imageLaw μ w (place t))

def level (μ : Measure Space) (w : Space → ℝ) (t : ℝ) : ℝ :=
  (height μ w t).toReal

theorem height_test {μ : Measure Space} {w : Space → ℝ} {φ : ℂ → ℝ≥0∞}
    (t : ℝ) (hw : Measurable w) (hφ : Test φ) :
    (∫⁻ ω, ENNReal.ofReal (w ω) * φ (place t ω) ∂μ) ≤ height μ w t := by
  rw [← imageLaw_test hw (place_meas t) hφ.1]
  exact test_le_H _ hφ

end CountingBounds.Paper
end

/-!
# Measurability of the potential on actual records

The physical measure is absolutely continuous as soon as the driver has
positive elapsed time. At a point start the price factor vanishes at time
zero, so no density of the initial point mass is needed.
-/

noncomputable section
attribute [local instance 2000] FiniteDimensional.rclike_to_real
namespace CountingBounds.Paper
open MeasureTheory ProbabilityTheory Hidden Hidden.Drivers Records
open scoped ENNReal NNReal

def stake (i : ℝ) (μ : Measure Space) (w : Space → ℝ) (t : ℝ) :=
  ENNReal.ofReal (v i t * Real.sqrt (v i t) * level μ w t)

theorem image_finite {μ : Measure Space} {w : Space → ℝ} (t : ℝ) (hw : Integrable w μ) :
    IsFiniteMeasure (imageLaw μ w (place t)) := by
  have := isFiniteMeasure_withDensity_ofReal hw.2
  unfold imageLaw
  infer_instance

variable {W : Measure DriverPath} [IsProbabilityMeasure W]

theorem image_ac (hw : IsBrownianReal coord W) {i t : ℝ} (hi : i = 0 ∨ i = 1)
    (y : Plane) (ht : 0 < v i t) (w : Space → ℝ) :
    imageLaw (model W i y) w (place t) ≪ volume := by
  let d : ℝ := (i.toNNReal + t.toNNReal : ℝ≥0)
  have hd : 0 < d := by
    unfold d
    rw [NNReal.coe_pos]
    rcases hi with rfl | rfl
    · rw [v, ite_eq_left rfl, Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos t),
        zero_mul, Real.sinh_pos_iff] at ht
      exact add_pos_of_nonneg_of_pos (by positivity) (Real.toNNReal_pos.mpr ht)
    · exact add_pos_of_pos_of_nonneg (Real.toNNReal_pos.mpr one_pos) (by positivity)
  let J := Prod.map (dx 0 d.toNNReal) (dx 0 d.toNNReal)
  have hj : Measurable J := (dx_meas _ _).prodMap (dx_meas _ _)
  have hl : (Direction.double W).map J = heat d := by
    rw [Direction.double, show J = Prod.map (dx 0 d.toNNReal) (dx 0 d.toNNReal) from rfl,
      ← Measure.map_prod_map _ _ (dx_meas _ _) (dx_meas _ _), dx_law hw _ hd,
      gaussian_product hd]
  let F := fun z : Plane => Polar.pack (y + z)
  have hp : MeasurePreserving F volume volume :=
    (measurePreserving_add_left volume (Polar.pack y)).comp Polar.pack_preserves
  have he : place t ∘ Direction.run i y = F ∘ J := by
    funext ω
    have hd' : d.toNNReal = i.toNNReal + t.toNNReal := Real.toNNReal_coe
    simp [place, Direction.run_read, F, J, hd', Prod.map, dx, coord, DriverPath.start]
  have ha : heat d ≪ volume := withDensity_absolutelyContinuous _ _
  have hs := (ha.map hp.measurable)
  rw [hp.map_eq] at hs
  refine ((withDensity_absolutelyContinuous _ _).map (place_meas t)).trans ?_
  have hr := Direction.run_law hw i y
  rw [model, ← hr.map_eq, Measure.map_map (place_meas t) hr.measurable, he,
    ← Measure.map_map hp.measurable hj, hl]
  exact hs

variable {X : Type*} [MeasurableSpace X] {U : X → ℝ} {B : X → Space → ℝ}

theorem image_meas (μ : Measure Space) [SFinite μ] (hu : Measurable U)
    (hb : Measurable (Function.uncurry B)) :
    Measurable (fun x => imageLaw μ (B x) (place (U x))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let φ := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hφ : Measurable φ := measurable_const.indicator hs
  have hp : Measurable (fun p : X × Space => place (U p.1) p.2) :=
    Polar.pack_meas.comp (Compensation.signal_meas.comp
      ((hu.comp measurable_fst).prodMk measurable_snd))
  have he (x : X) : imageLaw μ (B x) (place (U x)) s =
      ∫⁻ ω, ENNReal.ofReal (B x ω) * φ (place (U x) ω) ∂μ := by
    have hbx : Measurable (B x) := hb.comp measurable_prodMk_left
    rw [← imageLaw_test hbx (place_meas _) hφ,
      show φ = s.indicator (fun _ => (1 : ℝ≥0∞)) from rfl,
      lintegral_indicator_const hs, one_mul]
  simp_rw [he]
  exact (hb.ennreal_ofReal.mul (hφ.comp hp)).lintegral_prod_right'

theorem stake_meas (hw : IsBrownianReal coord W) {i : ℝ} (hi : i = 0 ∨ i = 1)
    (y : Plane) (hu : Measurable U) (hb : Measurable (Function.uncurry B))
    (hint : ∀ x, Integrable (B x) (model W i y)) :
    Measurable (fun x => stake i (model W i y) (B x) (U x)) := by
  let μ := model W i y
  let f := fun x => if 0 < v i (U x) then imageLaw μ (B x) (place (U x)) else 0
  have hv := (continuous_v i).measurable.comp hu
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const hv) (image_meas μ hu hb) measurable_const
  have hfin (x : X) : IsFiniteMeasure (f x) := by
    unfold f
    split
    · exact image_finite _ (hint x)
    · infer_instance
  have hac (x : X) : f x ≪ volume := by
    unfold f
    split
    next h => exact image_ac hw hi y h _
    next => exact Measure.AbsolutelyContinuous.zero _
  have he (x : X) : stake i μ (B x) (U x) =
      ENNReal.ofReal (v i (U x) * Real.sqrt (v i (U x)) * (H (f x)).toReal) := by
    unfold stake level height f
    split
    · rfl
    next h => simp [Real.sqrt_eq_zero_of_nonpos (not_lt.mp h)]
  change Measurable (fun x => stake i μ (B x) (U x))
  simp_rw [he]
  exact ((hv.mul hv.sqrt).mul (H_meas hf hfin hac).ennreal_toReal).ennreal_ofReal

end CountingBounds.Paper
end
