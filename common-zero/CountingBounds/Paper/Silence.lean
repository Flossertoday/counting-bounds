module

public import CountingBounds.Paper.Uncapped
public import CountingBounds.Paper.Mesh

@[expose] public section

/-!
# Splitting the true likelihood after the last recorded click

If the accumulated command energy is finite, the only new factor between
the two endpoints is survival. An infinite accumulated energy is handled
separately, directly on the nonnegative likelihood.
-/

noncomputable section
namespace CountingBounds.Paper
open Set MeasureTheory Real Hidden Hidden.Drivers Records
open scoped ENNReal

variable {s t : ℝ} {a : ℝ → Plane}

def gapCost (a : ℝ → Plane) (s t : ℝ) (ω : Space) :=
  ∫ u in Ioc s t, ‖place u ω - Polar.pack (a u)‖ ^ 2

theorem gap_split (ha : Polar.useful t a) (hs : 0 ≤ s) (hst : s ≤ t)
    (r : Record) (ω : Space) :
    ENNReal.ofReal (weight a r t ω) =
      ENNReal.ofReal (weight a r s ω) * ex (-(gapCost a s t ω)) := by
  have hi := (useful_iff_rate ha.1 t ω).mp ha
  have he : Polar.cost t a ω = Polar.cost s a ω + gapCost a s t ω := by
    unfold gapCost place Polar.cost
    simp_rw [←Polar.pack_sub,Polar.pack_q]
    rw [←intervalIntegral.integral_of_le (hs.trans hst),←intervalIntegral.integral_of_le hs,
      ←intervalIntegral.integral_of_le hst]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr
        (hi.mono_set (Ioc_subset_Ioc le_rfl hst)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
        (hi.mono_set (Ioc_subset_Ioc hs le_rfl)))).symm
  rw [weight,weight,he,neg_add,exp_add,mul_right_comm,
    ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (fixed_pos _ _ _))]
  rfl

end CountingBounds.Paper
end

/-!
# Exponential decay during silence

Transport bounded tests backwards along a symmetric mesh, using the
same centre at both ends of each step. The variance of the command
within a cell can only increase the true cost. Fatou's lemma passes
the estimate to the true likelihood for every measurable command.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Real ProbabilityTheory Hidden Hidden.Drivers Records Set
open scoped ENNReal

variable {s t : ℝ} {W : Measure DriverPath} [IsProbabilityMeasure W]
    {a : ℝ → Plane} {r : Record}

private theorem mesh_price (hw : IsBrownianReal coord W) (p : Measure Plane)
    [IsProbabilityMeasure p] (ha : Measurable a) (hs : 0 ≤ s)
    (hr : ∀ j, r.2 j ≤ s) {φ : ℂ → ℝ≥0∞} (hφ : Test φ)
    {h : ℝ} (hh : 0 < h) (c : ℕ → ℂ) (n : ℕ) :
    ENNReal.ofReal (1+h) ^ n * (∫⁻ ω,
      ENNReal.ofReal (weight a r s ω) * φ (place (s + n*h) ω) *
      ex (-(meshCost s h c (fun u => place u ω) n)) ∂source p W) ≤
        height (source p W) (weight a r s) s := by
  obtain ⟨ψ,hψ,he⟩ := mesh_chain hw p hs hh n c
    (known_weight hw ha hs hr).ennreal_ofReal hφ
    (fun _ hf => hf.mesh_step hh (mesh_ground hh))
  refine le_trans ?_ (he.trans_le (height_test s (weight_meas ha r s) hψ))
  refine le_of_eq (congrArg (_ * ·) (lintegral_congr fun ω => ?_))
  exact mul_right_comm _ _ _

private theorem mesh_end (s t : ℝ) (n : ℕ) :
    s + ((n+1 : ℕ) : ℝ) * meshWidth s t n = t := by
  rw [Nat.cast_succ,meshWidth,mul_div_cancel₀ _ (by positivity)]
  ring

/-- Integrated form of (7) for every initial law. The earlier weight
already includes all recorded arrivals, including one exactly at s. -/
theorem raw_silence (hw : IsBrownianReal coord W) (p : Measure Plane) [IsProbabilityMeasure p]
    (ha : Measurable a) (hs : 0 ≤ s) (hst : s < t) (hr : ∀ j, r.2 j ≤ s) :
    height (source p W) (rawWeight a r t) t ≤
      ex (s - t) * height (source p W) (rawWeight a r s) s := by
  apply H_le
  intro φ hφ
  rw [imageLaw_test (rawWeight_meas ha r t) (place_meas t) hφ.1, rawWeight_eq ha r t]
  by_cases he : Polar.useful t a
  case neg => simp [he]
  have he' : Polar.useful s a := ⟨ha, he.2.mono_set (Ioc_subset_Ioc_right hst.le)⟩
  rw [ite_eq_left he, rawWeight_eq ha r s, ite_eq_left he']
  have hi : IntegrableOn (fun u => ‖Polar.pack (a u)‖ ^ 2) (Ioc s t) := by
    simpa only [Polar.pack_q] using he.2.mono_set (Ioc_subset_Ioc hs le_rfl)
  obtain ⟨c,hc⟩ := mesh_exists hst (Polar.pack_meas.comp ha) hi
  let F := fun n (ω : Space) => meshCost s (meshWidth s t n) (c n) (fun u => place u ω) (n+1)
  have bound (ω : Space) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in Filter.atTop, F n ω ≤ gapCost a s t ω + ε :=
    hc (fun u => place u ω) (Complex.equivRealProdCLM.symm.continuous.comp (Drivers.paths ω)) ε hε
  refine le_trans (le_of_eq ?_) (mesh_limit (μ := source p W) hst
    ((weight_meas ha r s).ennreal_ofReal.mul (hφ.1.comp (place_meas t)))
    (fun n => meshCost_meas _ _ (c n) (n+1)) bound ?_)
  · refine lintegral_congr fun ω => ?_
    rw [gap_split he hs hst.le]
    exact mul_right_comm _ _ _
  · intro n
    have hh : 0 < meshWidth s t n := div_pos (sub_pos.mpr hst) (by positivity)
    have h := mesh_price hw p ha hs hr hφ hh (c n) (n+1)
    rw [mesh_end] at h
    exact h

theorem raw_falling (hw : IsBrownianReal coord W) (i : ℝ) (y : Plane)
    (ha : Measurable a) (hs : 0 ≤ s) (hr : ∀ j, r.2 j ≤ s)
    (hf : ∀ u ∈ Icc s t, height (model W i y) (rawWeight a r u) u ≠ ∞) :
    AntitoneOn (fun u => exp u * level (model W i y) (rawWeight a r u) u) (Icc s t) := by
  intro u hu z _ huz
  rcases huz.eq_or_lt with rfl|hlt
  · exact le_rfl
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ex_lt _).ne (hf u hu))
    (raw_silence hw (Direction.originLaw W i y) ha (hs.trans hu.1) hlt (fun j => (hr j).trans hu.1))
  rw [ENNReal.toReal_mul, ex, ENNReal.toReal_ofReal (exp_pos _).le] at h
  refine (mul_le_mul_of_nonneg_left h (exp_pos z).le).trans_eq ?_
  rw [← mul_assoc, ← exp_add, show z+(u-z) = u by ring]
  rfl

end CountingBounds.Paper
end
