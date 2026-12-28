module

public import CountingBounds.Paper.Dual
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Weighted image laws on the complex plane
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The image of the weighted measure, with negative weights clipped to zero. -/
def imageLaw (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) : Measure ℂ :=
  (μ.withDensity (fun ω => ENNReal.ofReal (w ω))).map x

variable {μ : Measure Ω} {w : Ω → ℝ} {x : Ω → ℂ}

theorem imageLaw_test (hw : Measurable w) (hx : Measurable x)
    {φ : ℂ → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ z, φ z ∂imageLaw μ w x) = ∫⁻ ω, ENNReal.ofReal (w ω) * φ (x ω) ∂μ := by
  rw [imageLaw, lintegral_map hφ hx]
  exact lintegral_withDensity_eq_lintegral_mul μ hw.ennreal_ofReal (hφ.comp hx)

end CountingBounds.Paper
end

/-!
# Scaling and centering the planar potential
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {x : Ω → ℂ}

theorem H_smul (hw : Measurable w) (hx : Measurable x) {s : ℝ} (hs : 0 ≤ s) :
    H (imageLaw μ (fun ω => s * w ω) x) = ENNReal.ofReal s * H (imageLaw μ w x) := by
  simp only [H, ENNReal.mul_iSup]
  refine iSup_congr fun φ => iSup_congr fun hφ => ?_
  have hm : Measurable (fun ω => s * w ω) := measurable_const.mul hw
  rw [imageLaw_test hm hx hφ.1, imageLaw_test hw hx hφ.1]
  simp_rw [ENNReal.ofReal_mul hs, mul_assoc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The planar Jacobian cancels the square of the amplitude of the test. -/
theorem Test.affine {φ : ℂ → ℝ≥0∞} (hφ : Test φ) {r : ℝ} (hr : 0 < r) (a : ℂ) :
    Test (fun z => ENNReal.ofReal r * φ (r • z + a)) := by
  refine ⟨measurable_const.mul (hφ.1.comp ((measurable_const_smul r).add measurable_const)),
    ?_, ?_⟩
  · obtain ⟨C, hC, h⟩ := hφ.2.1
    exact ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun z => mul_le_mul_right (h _) _⟩
  · have hm : Measurable (fun z : ℂ => φ (z + a) ^ 2) :=
      (hφ.1.comp (measurable_id.add measurable_const)).pow_const 2
    simp_rw [mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      ← lintegral_map hm (measurable_const_smul r), Measure.map_addHaar_smul _ hr.ne',
      lintegral_smul_measure, smul_eq_mul, Complex.finrank_real_complex,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r)), ← mul_assoc,
      ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (sq_nonneg _),
      mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), ENNReal.ofReal_one, one_mul,
      lintegral_add_right_eq_self (fun z => φ z ^ 2) a]
    exact hφ.2.2

private theorem H_affine_le (hw : Measurable w) (hx : Measurable x)
    {r : ℝ} (hr : 0 < r) (a : ℂ) :
    ENNReal.ofReal r * H (imageLaw μ w (fun ω => r • x ω + a)) ≤ H (imageLaw μ w x) := by
  rw [H, ENNReal.mul_iSup]
  refine iSup_le fun φ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hφ => ?_
  have ht := test_le_H (imageLaw μ w x) (hφ.affine hr a)
  rw [imageLaw_test hw hx (hφ.affine hr a).1] at ht
  have hm : Measurable (fun ω => r • x ω + a) := (hx.const_smul r).add measurable_const
  rw [imageLaw_test hw hm hφ.1,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simpa only [mul_left_comm (ENNReal.ofReal r)] using ht

theorem H_dilate (hw : Measurable w) (hx : Measurable x) {s : ℝ} (hs : 0 < s) (a : ℂ) :
    H (imageLaw μ w (fun ω => (x ω - a) / (Real.sqrt s : ℂ))) =
      ENNReal.ofReal (Real.sqrt s) * H (imageLaw μ w x) := by
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  let y : Ω → ℂ := fun ω => r⁻¹ • (x ω - a)
  have hy : Measurable y := (hx.sub measurable_const).const_smul r⁻¹
  have he : (fun ω => (x ω - a) / (Real.sqrt s : ℂ)) = y := by
    funext ω
    simp only [y, r, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [he]
  apply le_antisymm
  · have h := H_affine_le (μ := μ) hw hx (inv_pos.mpr hr) (-(r⁻¹ • a))
    have ey : (fun ω => r⁻¹ • x ω + -(r⁻¹ • a)) = y := by
      funext ω
      simp only [y, sub_eq_add_neg, smul_add, smul_neg]
    rw [ey] at h
    have h' := mul_le_mul_right h (ENNReal.ofReal r)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne',
      ENNReal.ofReal_one, one_mul] at h'
  · simpa only [y, smul_inv_smul₀ hr.ne', sub_add_cancel] using
      H_affine_le (μ := μ) hw hy hr a

end CountingBounds.Paper
end
