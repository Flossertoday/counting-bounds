module

public import CountingBounds.Paper.Convolution
public import CountingBounds.Gaussian.Tests
public import CountingBounds.Paper.Dual

@[expose] public section

/-!
# Four Gaussian polynomial moments

The unnormalized monomials have squared norms `j!`. Changing the Gaussian
variance to `t` contributes `t^j`, and inserting one radial power raises the
factorial. The last two specializations are the weights in (8).
-/

noncomputable section
namespace CountingBounds.Paper
open Real MeasureTheory PairTest Polar
open scoped ENNReal

private theorem poly_moment (P : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Mean law (fun z => poly P z * (size z ^ m * basisK t (size z)))
      (∑ j ∈ P.support, t ^ (j + m) * ((j + m).factorial : ℝ) * ‖P.coeff j‖ ^ 2) := by
  have hm : Measurable (fun z => poly P z * (size z ^ m * basisK t (size z))) :=
    (poly_cont P).measurable.mul ((size_meas.pow_const m).mul
      ((basisK_cont t).measurable.comp size_meas))
  refine Mean.of_nonneg hm (fun z => mul_nonneg (poly_pos P z)
    (mul_nonneg (pow_nonneg (size_pos z) m) (basisK_pos ht _).le))
    (Finset.sum_nonneg fun _ _ => by positivity) ?_
  have hi (z : ℂ) :
      ENNReal.ofReal (poly P z * (size z ^ m * basisK t (size z))) * density 1 z =
        ENNReal.ofReal (1 / t) * (mag z ^ m * mag (P.eval z) * density t z) := by
    rw [ENNReal.ofReal_mul (poly_pos P _), ENNReal.ofReal_mul (pow_nonneg (size_pos z) m),
      ENNReal.ofReal_pow (size_pos z), mul_assoc, mul_assoc, weighted_density ht]
    change mag (P.eval z) * (mag z ^ m * _) = _
    ac_rfl
  rw [law_formula hm.ennreal_ofReal]
  simp_rw [hi]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← wt, exact_modes ht,
    Finset.mul_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mag, term, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_succ t (j + m)]
  have hp := Real.pi_pos
  field_simp

theorem poly_modes (P : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    HasSum (fun j : ℕ => t ^ (j + m) * ((j + m).factorial : ℝ) * ‖P.coeff j‖ ^ 2)
      (∫ z, poly P z * (size z ^ m * basisK t (size z)) ∂law) := by
  rw [(poly_moment P ht m).2]
  exact hasSum_sum_of_ne_finset_zero fun _ hj => by
    simp [Polynomial.notMem_support_iff.mp hj]

theorem poly_mass (P : Polynomial ℂ) :
    HasSum (coeffEnergy P.coeff) (∫ z, poly P z ∂law) := by
  unfold coeffEnergy
  simpa [basisK] using poly_modes P one_pos 0

theorem poly_rate (P : Polynomial ℂ) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * coeffEnergy P.coeff j)
      (∫ z, poly P z * size z ∂law) := by
  simpa [coeffEnergy, basisK, Nat.factorial_succ, mul_assoc] using poly_modes P one_pos 1

private theorem basis_half (x : ℝ) : basisK (1 / 2) x = 2 * exp (-x) := by
  unfold basisK
  norm_num

theorem poly_peak (P : Polynomial ℂ) :
    HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j * coeffEnergy P.coeff j)
      (∫ z, poly P z * (2 * exp (-size z)) ∂law) := by
  simpa only [coeffEnergy, basis_half, mul_assoc, Nat.add_zero, pow_zero, one_mul] using
    poly_modes P (show 0 < (1 / 2 : ℝ) by norm_num) 0

theorem poly_peak_int (P : Polynomial ℂ) :
    Integrable (fun z => poly P z * (2 * exp (-size z))) law := by
  simpa only [basis_half, pow_zero, one_mul] using
    (poly_moment P (show 0 < (1 / 2 : ℝ) by norm_num) 0).1

theorem poly_drop (P : Polynomial ℂ) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j * coeffEnergy P.coeff j)
      (∫ z, poly P z * (4 * size z * exp (-size z)) ∂law) := by
  have h := (poly_modes P (show 0 < (1 / 2 : ℝ) by norm_num) 1).mul_left 2
  rw [← integral_const_mul] at h
  have he (z : ℂ) : 2 * (poly P z * (size z ^ 1 * basisK (1 / 2) (size z))) =
      poly P z * (4 * size z * exp (-size z)) := by
    rw [basis_half]
    ring
  simp_rw [he] at h
  refine h.congr_fun fun j => ?_
  rw [coeffEnergy, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  ring

end CountingBounds.Paper
end

/-!
# Bounded tests of the polynomial density

Squaring the density introduces a second Gaussian. Cauchy–Schwarz against
Lebesgue measure reduces the bound to the half-weighted coefficients of
the square of the polynomial.
-/

noncomputable section
namespace CountingBounds.Paper
open Real MeasureTheory PairTest
open scoped ENNReal

private theorem test_cauchy {φ f : ℂ → ℝ≥0∞} (hφ : Test φ) (hf : Measurable f) :
    (∫⁻ z, f z * φ z) ^ 2 ≤ (∫⁻ z, f z ^ 2) * ENNReal.ofReal (2 * π) := by
  have h2 : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2
    hf.aemeasurable hφ.1.aemeasurable
  have hs (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← ENNReal.rpow_two, one_div, ENNReal.rpow_inv_rpow (by norm_num)]
  have hh := pow_le_pow_left' h 2
  simp only [Pi.mul_apply, ENNReal.rpow_two, mul_pow, hs] at hh
  exact hh.trans (mul_le_mul' le_rfl hφ.2.2)

private theorem pdf_scaled (z : ℂ) :
    pdf z * ENNReal.ofReal (2 * π) = ENNReal.ofReal (2 * exp (-size z)) := by
  have hp := Real.pi_pos
  change (ENNReal.ofReal (1 / π) * ENNReal.ofReal (exp (-(1 / 1) * size z))) * _ = _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    div_one, neg_one_mul]
  congr 1
  field_simp

private theorem density_sq (P : Polynomial ℂ) :
    (∫⁻ z, (pdf z * ENNReal.ofReal (poly P z)) ^ 2) * ENNReal.ofReal (2 * π) =
      ENNReal.ofReal (∫ z, poly (P * P) z * (2 * exp (-size z)) ∂law) := by
  have hm : Measurable (fun z => poly (P * P) z * (2 * exp (-size z))) := by fun_prop
  rw [ofReal_integral_eq_lintegral_ofReal (poly_peak_int (P * P))
      (ae_of_all _ fun z => mul_nonneg (poly_pos _ _) (by positivity)),
    law_density, lintegral_withDensity_eq_lintegral_mul _ pdf_meas hm.ennreal_ofReal,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul (poly_pos _ _), ← pdf_scaled,
    show poly (P * P) z = poly P z ^ 2 by
      simp only [poly, Polynomial.eval_mul, size_mul, sq],
    ENNReal.ofReal_pow (poly_pos _ _), mul_pow, sq (pdf z)]
  ac_rfl

theorem poly_test {φ : ℂ → ℝ≥0∞} (hφ : Test φ) (P : Polynomial ℂ) {S : ℝ}
    (hs : HasSum (halfEnergy (P * P).coeff) S) :
    (∫ z, poly P z * (φ z).toReal ∂law) ^ 2 ≤ S := by
  have he : (∫ z, poly (P * P) z * (2 * exp (-size z)) ∂law) = S := by
    refine (poly_peak (P * P)).unique (hs.congr_fun fun j => ?_)
    rw [halfEnergy, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  have hs0 : 0 ≤ S := he ▸ integral_nonneg fun z => mul_nonneg (poly_pos _ _) (by positivity)
  have hm : Measurable (fun z => poly P z * (φ z).toReal) :=
    (poly_cont P).measurable.mul hφ.1.ennreal_toReal
  have hc := test_cauchy hφ (pdf_meas.mul (poly_cont P).measurable.ennreal_ofReal)
  change (∫⁻ z, pdf z * ENNReal.ofReal (poly P z) * φ z) ^ 2 ≤
    (∫⁻ z, (pdf z * ENNReal.ofReal (poly P z)) ^ 2) * _ at hc
  rw [density_sq, he] at hc
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z => mul_nonneg (poly_pos _ _) ENNReal.toReal_nonneg)
      hm.aestronglyMeasurable, ← ENNReal.toReal_pow, law_density,
    lintegral_withDensity_eq_lintegral_mul _ pdf_meas hm.ennreal_ofReal]
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (le_trans (pow_le_pow_left' (lintegral_mono ?_) 2) hc))
    (ENNReal.toReal_ofReal hs0).le
  intro z
  rw [Pi.mul_apply, ENNReal.ofReal_mul (poly_pos P _), ← mul_assoc]
  exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le

end CountingBounds.Paper
end
