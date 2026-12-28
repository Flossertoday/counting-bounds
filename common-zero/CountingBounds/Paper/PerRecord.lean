module

public import CountingBounds.Paper.Raw
public import CountingBounds.Paper.Silence
public import CountingBounds.Paper.Ledger

@[expose] public section

/-!
# The time-dependent inequality for a single ordered history

Both prices use the true record likelihood. If the integrated click mass
is infinite, so is the right side. Otherwise that same mass controls
the click price, without any energy assumption on the command.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory ProbabilityTheory Real Set Hidden Hidden.Drivers PairTest Records Arrival
open scoped ENNReal

variable {t s T i : ℝ} {a : ℝ → Plane}
    {W : Measure DriverPath} [IsProbabilityMeasure W] {r : Record}

def value (i : ℝ) (μ : Measure Space) (w : Space → ℝ) (t : ℝ) :=
  v i t * √(v i t) * level μ w t

theorem value_nonneg (i : ℝ) (μ : Measure Space) (w : Space → ℝ) (t : ℝ) :
    0 ≤ value i μ w t := by
  unfold value
  rcases le_total 0 (v i t) with h|h
  · exact mul_nonneg (mul_nonneg h (sqrt_nonneg _)) ENNReal.toReal_nonneg
  · simp [sqrt_eq_zero_of_nonpos h]

theorem value_le (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (ht : 0 ≤ t) (ha : Measurable a) (y : Plane) (r : Record) :
    value i (model W i y) (rawWeight a r t) t ≤ amount (model W i y) (rawWeight a r t) := by
  rw [value, mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (sqrt_nonneg _) ENNReal.toReal_nonneg)
    (v_le_one i t)).trans (raw_cap hw hi ht ha y r)

theorem empty_mass (hw : IsBrownianReal coord W) (i : ℝ) (y : Plane)
    (ha : Measurable a) (hr : r.1 = 0) (t : ℝ) :
    amount (model W i y) (rawWeight a r t) ≤ 1 := by
  obtain ⟨n,x⟩ := r
  change n = 0 at hr
  subst n
  have h := integral_mono (rawWeight_int hw i y ha ⟨0,x⟩ t) (integrable_const (1:ℝ))
    (fun ω => (rawWeight_le ha ⟨0,x⟩ t ω).trans_eq (by simp [fixed]))
  simpa [amount] using h

theorem last_zero (hr : Hidden.Good T r) (h : last r = 0) : r.1 = 0 := by
  obtain ⟨_|n,x⟩ := r
  · rfl
  exact ((hr.2 (Fin.last n)).1.ne' h).elim

private theorem raw_mass_int (hw : IsBrownianReal coord W) (i : ℝ) (y : Plane)
    (ha : Measurable a) (r : Record) (s T : ℝ) :
    IntegrableOn (fun t => amount (model W i y) (rawWeight a r t)) (Ioc s T) := by
  have hb : IntegrableOn (fun _ => amount (model W i y) (fixed a r)) (Ioc s T) :=
    integrableOn_const (by simp)
  refine hb.mono' (raw_amount_meas _ ha r).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hp : 0 ≤ amount (model W i y) (rawWeight a r t) := integral_nonneg (rawWeight_pos _ _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  exact integral_mono (rawWeight_int hw i y ha r t) (fixed_mom hw i y a r).int
    (rawWeight_le ha r t)

theorem value_int (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1) (ha : Measurable a)
    (y : Plane) (r : Record) (hs : 0 ≤ s)
    (hl : IntegrableOn (fun t => amount (model W i y) (rawClick a r t)) (Ioc s T)) :
    IntegrableOn (fun t => value i (model W i y) (rawClick a r t) t) (Ioc s T) := by
  have hm : Measurable (fun t => value i (model W i y) (rawClick a r t) t) := by
    have hh := (stake_meas hw hi y (U := id) measurable_id (B := rawClick a r)
      (rawClick_time ha r) (rawClick_int hw i y ha r)).ennreal_toReal
    change Measurable (fun t =>
      (ENNReal.ofReal (value i (model W i y) (rawClick a r t) t)).toReal) at hh
    simpa only [ENNReal.toReal_ofReal (value_nonneg _ _ _ _)] using hh
  refine hl.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (value_nonneg _ _ _ _), ← raw_mark a r t]
  exact value_le hw hi (hs.trans ht.1.le) ha y (put r t)

/-- The terminal contribution is retained, including on a zero-length interval. -/
theorem per_record (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (hT : 0 ≤ T) (ha : Measurable a) (y : Plane) (hr : Hidden.Good T r)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    let ν := model W i y
    stake i ν (rawWeight a r T) T +
      (∫⁻ u in Ioc (last r) T, stake i ν (rawClick a r u) u +
        ENNReal.ofReal (A z * v i u ^ 2) * rawMass ν a r u) ≤
      stake i ν (rawWeight a r (last r)) (last r) +
        ∫⁻ u in Ioc (last r) T, ENNReal.ofReal (D z) * rawLoss ν a r u +
          ENNReal.ofReal (err i u) * rawMass ν a r u := by
  let ν := model W i y
  have hl := last_pos hr
  have hu := last_le hT hr
  by_cases hf : (∫⁻ u in Ioc (last r) T, rawLoss ν a r u) = ∞
  · refine le_trans ?_ le_add_self
    refine le_trans ?_ (lintegral_mono fun _ => le_self_add)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (D_pos z)).ne']
    exact le_top
  have hL : IntegrableOn (fun u => amount ν (rawClick a r u)) (Ioc (last r) T) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (raw_click_amount_meas ν ha r).aestronglyMeasurable
      (ae_of_all _ fun t => integral_nonneg (rawClick_pos a r t))).mp hf
  refine record_ledger (i := i) (M := fun u => amount ν (rawWeight a r u))
    (L := fun u => amount ν (rawClick a r u)) (H := fun u => level ν (rawWeight a r u) u)
    (B := fun u => value i ν (rawClick a r u) u) hl hu (A_pos hz).le (D_pos z).le
    (raw_mass_int hw i y ha r _ _) hL (value_int hw hi ha y r hl hL)
    (fun u _ => integral_nonneg (rawWeight_pos _ _ _))
    (fun u _ => integral_nonneg (rawClick_pos _ _ _)) (fun _ _ => value_nonneg _ _ _ _)
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ h => raw_cap hw hi (hl.trans h.1) ha y r)
    (fun _ h => raw_step hw hi (hl.trans_lt h.1) ha y r hz hz1) ?_ ?_
  · intro s hs hv
    apply raw_falling hw i y ha (hl.trans hs.1) (fun j => (past_last hr j).trans hs.1)
    intro u h
    refine raw_height_fin hw hi ((hl.trans hs.1).trans h.1) ?_ ha y r
    rcases h.1.eq_or_lt with hsu|hsu
    · exact hsu ▸ hv
    exact v_pos ((hl.trans hs.1).trans hsu.le) (.inl ((hl.trans hs.1).trans_lt hsu))
  exact fun h _ u _ => empty_mass hw i y ha (last_zero hr h) u

end CountingBounds.Paper
end
