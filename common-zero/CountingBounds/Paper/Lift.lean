module

public import CountingBounds.Paper.Scalar
public import CountingBounds.Paper.Polynomial

@[expose] public section

/-!
# A common signed test for polynomial and general samples

The same test represents a family of polynomial integrals and the corresponding
sample integral. This correspondence is linear. Its order property is precisely
the one-copy hypothesis `PairTest.Tests`.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory PairTest
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {x : Ω → ℂ}
  {φ : ℂ → ℝ≥0∞} {p q : Polynomial ℂ → ℝ} {a b : ℝ}

/-- The witness is a single measurable function of at most quadratic growth. -/
def Paired (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) (p : Polynomial ℂ → ℝ) (a : ℝ) : Prop :=
  ∃ f : ℂ → ℝ, small f ∧ Mean μ (fun ω => w ω * f (x ω)) a ∧
    ∀ P, Mean law (fun z => poly P z * f z) (p P)

theorem Paired.of_small (h : Sample μ w x) {f : ℂ → ℝ} (hf : small f) :
    Paired μ w x (fun P => ∫ z, poly P z * f z ∂law) (∫ ω, w ω * f (x ω) ∂μ) :=
  ⟨f, hf, ⟨h.test_int hf, rfl⟩, fun P => ⟨(poly_sample P).test_int hf, rfl⟩⟩

theorem Paired.mass (h : Sample μ w x) :
    Paired μ w x (fun P => ∫ z, poly P z ∂law) (∫ ω, w ω ∂μ) := by
  have hs : small (fun _ => 1) :=
    ⟨measurable_const, 1, fun z => by simpa using cap_ge z⟩
  simpa only [mul_one] using Paired.of_small h hs

theorem Paired.mul (hp : Paired μ w x p a) (c : ℝ) :
    Paired μ w x (fun P => c * p P) (c * a) := by
  obtain ⟨f, ⟨hf, C, hC⟩, ha, hP⟩ := hp
  refine ⟨fun z => c * f z, ⟨measurable_const.mul hf, |c| * C, fun z => ?_⟩,
    (ha.mul c).congr (fun ω => mul_left_comm _ _ _) rfl,
    fun P => ((hP P).mul c).congr (fun z => mul_left_comm _ _ _) rfl⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)

theorem Paired.sub (hp : Paired μ w x p a) (hq : Paired μ w x q b) :
    Paired μ w x (fun P => p P - q P) (a - b) := by
  obtain ⟨f, ⟨hf, C, hC⟩, ha, hP⟩ := hp
  obtain ⟨g, ⟨hg, D, hD⟩, hb, hQ⟩ := hq
  refine ⟨fun z => f z - g z, ⟨hf.sub hg, C + D, fun z => ?_⟩,
    (ha.sub hb).congr (fun ω => (mul_sub _ _ _).symm) rfl,
    fun P => ((hP P).sub (hQ P)).congr (fun z => (mul_sub _ _ _).symm) rfl⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hC z) (hD z))

theorem Paired.add (hp : Paired μ w x p a) (hq : Paired μ w x q b) :
    Paired μ w x (fun P => p P + q P) (a + b) := by
  simpa only [neg_one_mul, sub_neg_eq_add] using hp.sub (hq.mul (-1))

theorem Paired.half (hp : Paired μ w x p a) :
    Paired μ w x (fun P => p P / 2) (a / 2) := by
  simpa only [one_div, inv_mul_eq_div] using hp.mul (1 / 2)

theorem Paired.le (hp : Paired μ w x p a) (hq : Paired μ w x q b)
    (h : Tests μ w x) (hpq : ∀ P, p P ≤ q P) : a ≤ b := by
  obtain ⟨f, hf, hab, hP⟩ := hq.sub hp
  rw [← sub_nonneg, ← hab.2]
  exact h.2 f hf fun P => (sub_nonneg.mpr (hpq P)).trans_eq (hP P).2.symm

theorem small_peak : small (fun z => 2 * Real.exp (-size z)) := by
  refine ⟨by fun_prop, 2, fun z => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr (size_pos z))).trans (cap_ge z)) (by norm_num)

theorem small_drop : small (fun z => 4 * size z * Real.exp (-size z)) := by
  refine ⟨by fun_prop, 4, fun z => ?_⟩
  have hz := size_pos z
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num))

theorem Test.small_value (hφ : Test φ) : small (fun z => (φ z).toReal) := by
  obtain ⟨C, hC, hc⟩ := hφ.2.1
  refine ⟨hφ.1.ennreal_toReal, C.toReal, fun z => ?_⟩
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono hC (hc z)).trans
    (le_mul_of_one_le_right ENNReal.toReal_nonneg (cap_ge z))

theorem Test.small_click (hφ : Test φ) : small (fun z => size z * (φ z).toReal) := by
  obtain ⟨C, hC, hc⟩ := hφ.2.1
  refine ⟨size_meas.mul hφ.1.ennreal_toReal, C.toReal, fun z => ?_⟩
  rw [abs_of_nonneg (mul_nonneg (size_pos _) ENNReal.toReal_nonneg), mul_comm]
  exact mul_le_mul (ENNReal.toReal_mono hC (hc z))
    (le_add_of_nonneg_left zero_le_one) (size_pos z) ENNReal.toReal_nonneg

private theorem click_plane {U d R : ℝ} (hR : 0 ≤ R)
    (hsq : U ^ 2 + d ^ 2 / 2 ≤ R ^ 2) (u v : ℝ) :
    u * U + v * d / 2 ≤ Real.sqrt (u ^ 2 + v ^ 2 / 2) * R := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (u ^ 2 + v ^ 2 / 2) * (U ^ 2 + d ^ 2 / 2) := by
      linarith only [sq_nonneg (u * d - v * U)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Transfer the supporting plane in the direction of the sample integrals.
The final square completion is valid even when both integrals vanish. -/
theorem Paired.click {r : Polynomial ℂ → ℝ} {c : ℝ}
    (hp : Paired μ w x p a) (hq : Paired μ w x q b) (hr : Paired μ w x r c)
    (h : Tests μ w x) (hr0 : ∀ P, 0 ≤ r P)
    (hsq : ∀ P, p P ^ 2 + q P ^ 2 / 2 ≤ r P ^ 2) :
    a ^ 2 + b ^ 2 / 2 ≤ c ^ 2 := by
  have hs := ((hp.mul a).add (hq.mul b).half).le
    (hr.mul (Real.sqrt (a ^ 2 + b ^ 2 / 2))) h
    (fun P => click_plane (hr0 P) (hsq P) a b)
  have he := Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 / 2 by positivity)
  linarith only [hs, he, sq_nonneg (Real.sqrt (a ^ 2 + b ^ 2 / 2) - c)]

end CountingBounds.Paper
end

/-!
# The one-copy test principle implies the mixed-state estimates (8) and (9)

Apply the projection bound first to `P` and then to `X * P`. Only scalar
linear inequalities are passed to the given sample, including for (9).
Neither normalization nor an explicit decomposition of the sample is needed.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory PairTest Polynomial
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {x : Ω → ℂ}
  {φ : ℂ → ℝ≥0∞} {y : ℝ}

private theorem pure_test_le (hφ : Test φ) (P : Polynomial ℂ) :
    (∫ z, poly P z * (φ z).toReal ∂law) ≤ ∫ z, poly P z ∂law := by
  apply le_of_sq_le_sq _ (integral_nonneg (poly_pos P))
  have hs := polyHalf_hasSum (P * P)
  exact (poly_test hφ P hs).trans
    ((poly_convolution_le (poly_mass P) (poly_mass P) hs).trans_eq (sq _).symm)

private theorem pure_click (hφ : Test φ) (P : Polynomial ℂ) :
    (∫ z, poly P z * (size z * (φ z).toReal) ∂law) ^ 2 +
      (∫ z, poly P z * (4 * size z * Real.exp (-size z)) ∂law) ^ 2 / 2 ≤
      (∫ z, poly P z * size z ∂law) ^ 2 := by
  have hs := polyHalf_hasSum ((X * P) * (X * P))
  have h := poly_click_le (poly_rate P) (poly_rate P) (poly_drop P) (poly_drop P) hs
  have he (z : ℂ) : poly P z * (size z * (φ z).toReal) =
      poly (X * P) z * (φ z).toReal := by
    rw [poly, poly, eval_mul, eval_X, size_mul, mul_assoc, mul_left_comm]
  simp_rw [he]
  rw [sq (∫ z, poly P z * (4 * size z * Real.exp (-size z)) ∂law),
    sq (∫ z, poly P z * size z ∂law)]
  exact (add_le_add (poly_test hφ (X * P) hs) le_rfl).trans h

theorem lift_mass_le (h : Tests μ w x) :
    (∫ ω, w ω ∂μ) ≤ ∫ ω, w ω * size (x ω) ∂μ :=
  (Paired.mass h.1).le (Paired.of_small h.1 small_size) h fun P =>
    coeff_mass_le (coeffEnergy_nonneg _) (poly_mass P) (poly_rate P)

theorem lift_test_le (h : Tests μ w x) (hφ : Test φ) :
    (∫ ω, w ω * (φ (x ω)).toReal ∂μ) ≤ ∫ ω, w ω ∂μ :=
  (Paired.of_small h.1 hφ.small_value).le (Paired.mass h.1) h (pure_test_le hφ)

theorem lift_support (h : Tests μ w x) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    A y * (∫ ω, w ω ∂μ) - (∫ ω, w ω * size (x ω) ∂μ) / 2 ≤
    (∫ ω, w ω * (2 * Real.exp (-size (x ω))) ∂μ) +
      y * (∫ ω, w ω * (4 * size (x ω) * Real.exp (-size (x ω))) ∂μ) :=
  (((Paired.mass h.1).mul (A y)).sub (Paired.of_small h.1 small_size).half).le
    ((Paired.of_small h.1 small_peak).add ((Paired.of_small h.1 small_drop).mul y)) h fun P =>
      coeff_sum_support hy hy1 (coeffEnergy_nonneg _) (poly_mass P) (poly_rate P)
        (poly_peak P) (poly_drop P)

theorem lift_click (h : Tests μ w x) (hφ : Test φ) :
    (∫ ω, w ω * (size (x ω) * (φ (x ω)).toReal) ∂μ) ^ 2 +
      (∫ ω, w ω * (4 * size (x ω) * Real.exp (-size (x ω))) ∂μ) ^ 2 / 2 ≤
      (∫ ω, w ω * size (x ω) ∂μ) ^ 2 :=
  (Paired.of_small h.1 hφ.small_click).click (Paired.of_small h.1 small_drop)
    (Paired.of_small h.1 small_size) h
    (fun P => integral_nonneg fun z => mul_nonneg (poly_pos P z) (size_pos z)) (pure_click hφ)

end CountingBounds.Paper
end
