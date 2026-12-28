module

public import CountingBounds.Gaussian.Direction
public import CountingBounds.Paper.Clock

@[expose] public section

/-!
# A weighted Brownian increment and its one-step precision

Weighting the new increment by the current precision budget `K` makes
the old charge plus the new increment energy at most `K / (1 + d*K)`.
The new piece of the profile stays between zero and one.
-/

noncomputable section
namespace CountingBounds.Paper
open Set Real MeasureTheory ProbabilityTheory Hidden.Drivers Direction
open scoped NNReal ProbabilityTheory

variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X : DriverPath → ℝ}
  {t d K E : ℝ} {h : ℝ → ℝ}

def weightedGrow (t d K : ℝ) (h : ℝ → ℝ) (u : ℝ) :=
  (h u + K * ramp t d u) / (1+d*K)

theorem weightedGrow_cont (t d K : ℝ) (hh : Continuous h) :
    Continuous (weightedGrow t d K h) :=
  (hh.add (continuous_const.mul (ramp_cont t d))).div_const _

theorem weighted_extend (hx : Axis W t X h E) (hw : IsBrownianReal coord W)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hk : 0 ≤ K) :
    Axis W (t+d) ((1+d*K)⁻¹ • (X + K • step t d)) (weightedGrow t d K h)
      ((E+K^2*d)/(1+d*K)^2) := by
  have hf := hx.form.square hw
  have hs := (step_finite t d).smul K
  have hg := hs.square hw
  have hp : 0 < 1+d*K := by positivity
  refine ⟨(hx.form.add hs).smul _,?_,?_,?_,by have := hx.pos; positivity,
    weightedGrow_cont _ _ _ hx.cont,?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    rw [integral_const_mul,integral_add (hx.form.gaussian hw).integrable
      (((step_finite t d).gaussian hw).integrable.const_mul K),
      hx.zero_mean,integral_const_mul,step_mean hw]
    ring
  · intro u
    rw [covariance_smul_left,covariance_add_left hf hg ((finite.atTime _).square hw),
      covariance_smul_left,hx.profile,step_cross hw ht hd,weightedGrow,inv_mul_eq_div]
  · rw [covariance_smul_left,covariance_smul_right,covariance_add_left hf hg (hf.add hg),
      covariance_add_right hf hf hg,covariance_add_right hg hf hg]
    simp only [covariance_smul_left,covariance_smul_right,covariance_comm (step t d) X,
      hx.orth hw ht hd,hx.energy,step_energy hw ht hd]
    field_simp
    ring
  · simp only [weightedGrow,hx.start,ramp_left hd ht,mul_zero,add_zero,zero_div]
  · intro u hu
    rw [weightedGrow,hx.stop u (by linarith),ramp_right hd hu,mul_comm K d,div_self hp.ne']

omit [IsProbabilityMeasure W] in
theorem weighted_bill (hx : Axis W t X h E) (ht : 0 ≤ t) (hd : 0 ≤ d) (hk : 0 ≤ K) :
    bill 0 (t+d) (weightedGrow t d K h) ≤ bill 0 t h / (1+d*K)^2 + d := by
  have hc := bill_cont 0 (weightedGrow_cont t d K hx.cont)
  have h₀ : (∫ u in (0:ℝ)..t, weightedGrow t d K h (0+u)^2) =
      bill 0 t h / (1+d*K)^2 := by
    rw [bill,←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro u hu
    dsimp only
    rw [zero_add,weightedGrow,ramp_left hd hu.2,mul_zero,add_zero,div_pow]
  have h₁ : (∫ u in t..t+d, weightedGrow t d K h (0+u)^2) ≤ ∫ _ in t..t+d, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd)
      (hc.intervalIntegrable _ _) intervalIntegrable_const
    intro u hu
    rw [zero_add,weightedGrow,hx.stop u hu.1,ramp_mid hu]
    have hmin := sub_nonneg.mpr hu.1
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by positivity : 0 < 1+d*K),mul_comm d]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hk)
  rw [bill,←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (t+d)),h₀]
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
  linarith

theorem weighted_step (hx : Cheap W 0 t K) (hw : IsBrownianReal coord W)
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hk : 0 ≤ K) :
    Cheap W 0 (t+d) (K/(1+d*K)+d) := by
  obtain ⟨X,h,E,hi,hj⟩ := hx
  rw [zero_add] at hi
  rw [Cheap,zero_add]
  refine ⟨_,_,_,weighted_extend hi hw ht hd hk,?_⟩
  calc
    _ ≤ (E+K^2*d)/(1+d*K)^2 + (bill 0 t h/(1+d*K)^2+d) :=
      add_le_add le_rfl (weighted_bill hi ht hd hk)
    _ = (E+bill 0 t h+K^2*d)/(1+d*K)^2+d := by ring
    _ ≤ (K+K^2*d)/(1+d*K)^2+d :=
      add_le_add (div_le_div_of_nonneg_right (add_le_add hj le_rfl) (sq_nonneg _)) le_rfl
    _ = _ := by
      have hp : 0 < 1+d*K := by positivity
      field_simp

end CountingBounds.Paper
end

/-!
# Finite Gaussian directions at every strictly subcritical width

On a mesh of size `d` the weighted step preserves the precision bound
`1 / tanh t + d`. Thus the exact width can be approached using only
finite linear combinations of Brownian coordinates.
-/

noncomputable section
namespace CountingBounds.Paper
open Real MeasureTheory ProbabilityTheory Hidden Hidden.Drivers Direction

variable {W : Measure DriverPath} [IsProbabilityMeasure W] {t s d : ℝ}

theorem tanh_le_time (ht : 0 ≤ t) : tanh t ≤ t := by
  have h := intervalIntegral.integral_mono_on (μ := volume) ht
    (continuous_cosh.intervalIntegrable 0 t)
    (intervalIntegrable_const (c := cosh t))
    (fun x hx => cosh_le_cosh.mpr (by
      rw [abs_of_nonneg hx.1,abs_of_nonneg ht]
      exact hx.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_sinh x)
    (continuous_cosh.intervalIntegrable 0 t),sinh_zero,sub_zero,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
  rw [tanh_eq_sinh_div_cosh,div_le_iff₀ (cosh_pos t)]
  exact h

private theorem positive_tanh (ht : 0 < t) : 0 < tanh t := by
  simpa [v] using v_pos (i := 0) ht.le (.inl ht)

private theorem sum_tanh (ht : 0 < t) (hd : 0 < d) :
    (tanh t + tanh d) / (1 + tanh t * tanh d) = tanh (t+d) := by
  have hp : 0 < 1 + tanh t * tanh d :=
    add_pos one_pos (mul_pos (positive_tanh ht) (positive_tanh hd))
  rw [div_eq_iff hp.ne']
  simp only [tanh_eq_sinh_div_cosh]
  field_simp
  rw [cosh_add,sinh_add]

theorem precision_update (ht : 0 < t) (hd : 0 < d) :
    (1/tanh t+d)/(1+d*(1/tanh t+d)) ≤ 1/tanh (t+d) := by
  have hv := positive_tanh ht
  have hw := positive_tanh hd
  calc
    _ ≤ (1/tanh t+d)/(1+d*(1/tanh t)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd.le) hd.le))
    _ = (1+d*tanh t)/(tanh t+d) := by field_simp
    _ ≤ (1+tanh t*tanh d)/(tanh t+tanh d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_nonneg (sub_nonneg.mpr (tanh_le_time hd.le))
        (sub_nonneg.mpr (tanh_sq_lt_one t).le)]
    _ = _ := by rw [← sum_tanh ht hd,one_div,inv_div]

theorem cheap_mesh (hw : IsBrownianReal coord W) (hd : 0 < d) (n : ℕ) :
    Cheap W 0 ((n+1:ℝ)*d) (1/tanh ((n+1:ℝ)*d) + d) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul]
    exact (Rescale.start hw hd le_rfl).mono
      (add_le_add (one_div_le_one_div_of_le (positive_tanh hd) (tanh_le_time hd.le))
        (by linarith))
  | succ n ih =>
    rw [Nat.cast_succ,add_mul ((n:ℝ)+1) 1 d,one_mul]
    have ht : 0 < ((n:ℝ)+1)*d := by positivity
    have := positive_tanh ht
    exact (weighted_step ih hw ht.le hd.le (by positivity)).mono
      (add_le_add (precision_update ht hd) le_rfl)

/-- Every smaller width is witnessed by a finite Brownian axis. -/
theorem cheap_tanh (hw : IsBrownianReal coord W) (ht : 0 < t) (hs : 0 < s)
    (hlt : s < tanh t) : Cheap W 0 t (1/s) := by
  have hp := sub_pos.mpr (one_div_lt_one_div_of_lt hs hlt)
  obtain ⟨n,hn⟩ := exists_nat_gt (t/(1/s-1/tanh t))
  have hn' : 0 < (n:ℝ)+1 := by positivity
  let d := t/((n:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  have hl : d < 1/s-1/tanh t := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hp).mp (by linarith))
  have h := cheap_mesh hw hd n
  rw [show ((n:ℝ)+1)*d = t from mul_div_cancel₀ t hn'.ne'] at h
  exact h.mono (by linarith)

end CountingBounds.Paper
end
