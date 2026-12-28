module

public import CountingBounds.Paper.Projection

@[expose] public section

/-!
# Equality in the two-copy projection for the standard complex Gaussian

The density of the unnormalised monomial of degree m is |z|^(2m) times
the standard Gaussian. Squaring halves the Gaussian variance. Degrees zero
and one give the law before and after a count at its centre.
-/

noncomputable section
attribute [local instance 2000] FiniteDimensional.rclike_to_real
namespace CountingBounds.Paper

open Real MeasureTheory PairTest
open scoped ENNReal

private theorem pdf_sq (z : ℂ) :
    PairTest.pdf z ^ 2 = ENNReal.ofReal ((1 / π) ^ 2) * Polar.density (1 / 2) z := by
  rw [PairTest.pdf, mul_pow, ENNReal.ofReal_pow (by positivity), sq (Polar.density _ _),
    Polar.density, Polar.density, ← Hidden.ex_add]
  congr 2
  ring

theorem gaussian_power_sq (m : ℕ) :
    H (law.withDensity (fun z => ENNReal.ofReal (size z ^ m))) ^ 2 =
      ENNReal.ofReal (((m * 2).factorial : ℝ) / 4 ^ m) := by
  let g := fun z => ENNReal.ofReal (size z ^ m)
  have hg : Measurable g := (size_meas.pow_const m).ennreal_ofReal
  have : IsFiniteMeasure (law.withDensity g) :=
    isFiniteMeasure_withDensity_ofReal (plain_mean m).1.2
  have he : law.withDensity g = volume.withDensity (PairTest.pdf * g) := by
    rw [law_density, withDensity_mul _ pdf_meas hg]
  have ha : law.withDensity g ≪ volume := he ▸ withDensity_absolutelyContinuous _ _
  have hd : (law.withDensity g).rnDeriv volume =ᵐ[volume] PairTest.pdf * g := by
    rw [he]
    exact Measure.rnDeriv_withDensity volume (pdf_meas.mul hg)
  have hi : (∫⁻ z, (law.withDensity g).rnDeriv volume z ^ 2) =
      ∫⁻ z, ENNReal.ofReal ((1 / π) ^ 2) *
        (Polar.mag z ^ (m * 2) * Polar.density (1 / 2) z) := by
    apply lintegral_congr_ae
    filter_upwards [hd] with z hz
    rw [hz, Pi.mul_apply, mul_pow, pdf_sq, pow_mul,
      show g z = Polar.mag z ^ m from ENNReal.ofReal_pow (size_pos z) m]
    ac_rfl
  change H (law.withDensity g) ^ 2 = _
  rw [H_sq ha, hi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Polar.radial (by norm_num : (0 : ℝ) < 1 / 2), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_succ (1 / 2 : ℝ), pow_mul' (1 / 2 : ℝ),
    show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_pow (1 : ℝ) 4 m, one_pow]
  have hp := Real.pi_pos
  field_simp

theorem gaussian_H : H law = 1 := by
  have h : H law ^ 2 = 1 := by
    have hm := gaussian_power_sq 0
    simp only [pow_zero, ENNReal.ofReal_one] at hm
    change H (law.withDensity 1) ^ 2 = _ at hm
    simpa [withDensity_one] using hm
  rw [← ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) (H law), h, ENNReal.one_rpow]

theorem gaussian_click_sq :
    H (law.withDensity (fun z => ENNReal.ofReal (size z))) ^ 2 = ENNReal.ofReal (1 / 2) := by
  have h := gaussian_power_sq 1
  norm_num [Nat.factorial] at h ⊢
  exact h

theorem gaussian_energy : energy law (fun _ => 1) id = 1 := by
  simpa [energy] using (plain_mean 1).2

theorem gaussian_peak : peak law (fun _ => 1) id = 1 := by
  unfold peak
  simp only [id_eq, one_mul]
  have h := (radial_mean (by norm_num : (0 : ℝ) < 1 / 2) 0).2
  norm_num [basisK] at h
  exact h

theorem gaussian_deficit : deficit law (fun _ => 1) id = 1 := by
  have h := ((radial_mean (by norm_num : (0 : ℝ) < 1 / 2) 1).mul 2).2
  have he (z : ℂ) : 2 * (size z ^ 1 * basisK (1 / 2) (size z)) =
      4 * size z * exp (-size z) := by
    norm_num [basisK]
    ring
  simp_rw [he] at h
  norm_num [deficit] at h ⊢
  exact h

/-- The squared loss in (9) is exactly the bound for a centred count. -/
theorem gaussian_projection :
    (H (imageLaw law (struck (fun _ => 1) id) id)).toReal ^ 2 +
      deficit law (fun _ => 1) id ^ 2 / 2 = energy law (fun _ => 1) id ^ 2 := by
  simp only [imageLaw, struck, id_eq, one_mul, Measure.map_id, ← ENNReal.toReal_pow,
    gaussian_click_sq, gaussian_deficit, gaussian_energy]
  norm_num

end CountingBounds.Paper
end
