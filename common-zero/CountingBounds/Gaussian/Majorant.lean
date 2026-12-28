module

public import CountingBounds.Gaussian.Tests

@[expose] public section

/-!
# Polynomial radial and analytic approximations of a tilted circular Gaussian
-/

noncomputable section
namespace CountingBounds.ShiftTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Finset
variable {a d : ℝ} {b : ℂ} {φ : ℂ → ℝ}

open Polynomial

def analytic (b : ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ i ∈ range n, C (b^i / (i.factorial : ℂ)) * X ^ i

def radial (a : ℝ) (n : ℕ) (z : ℂ) :=
  ∑ i ∈ range n, (a * size z)^i / (i.factorial : ℝ)

theorem analytic_eval (b : ℂ) (n : ℕ) (z : ℂ) :
    (analytic b n).eval z = ∑ i ∈ range n, (b*z)^i / (i.factorial : ℂ) := by
  simp only [analytic,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_pow]
  exact sum_congr rfl fun _ _ => by ring

theorem analytic_lim (b z : ℂ) :
    Tendsto (fun n => poly (analytic b n) z) atTop (𝓝 (exp (2 * (b*z).re))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (b*z)).tendsto_sum_nat
  rw [←Complex.exp_eq_exp_ℂ] at h
  rw [two_mul,exp_add,←sq]
  simpa only [poly,size,analytic_eval,Complex.norm_exp] using (h.norm.pow 2)

theorem analytic_bound (b : ℂ) (n : ℕ) (z : ℂ) :
    poly (analytic b n) z ≤ exp (2*‖b‖*‖z‖) := by
  have he : ‖(analytic b n).eval z‖ ≤ exp ‖b*z‖ := by
    rw [analytic_eval]
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_div,norm_pow,Complex.norm_natCast] using
      Real.sum_le_exp_of_nonneg (norm_nonneg (b*z)) n
  rw [norm_mul] at he
  rw [mul_assoc,two_mul,exp_add,←sq]
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

theorem radial_lim (a : ℝ) (z : ℂ) :
    Tendsto (fun n => radial a n z) atTop (𝓝 (exp (a*size z))) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp _).tendsto_sum_nat

theorem radial_range (ha : 0 ≤ a) (n : ℕ) (z : ℂ) :
    0 ≤ radial a n z ∧ radial a n z ≤ exp (a*size z) := by
  have hp := mul_nonneg ha (size_pos z)
  exact ⟨sum_nonneg fun _ _ => by positivity,Real.sum_le_exp_of_nonneg hp n⟩

end CountingBounds.ShiftTest
end

/-!
# Absolute convergence under any strictly positive quadratic decay
-/

noncomputable section
namespace CountingBounds.ShiftTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Finset
variable {a d : ℝ} {b : ℂ} {φ : ℂ → ℝ}

theorem scaled_poly (hd : 0 < d) (P : Polynomial ℂ) :
    Integrable (fun z => poly P z * (cap z * basisK d (size z))) law := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    have hm : Measurable (fun z => poly (P+Q) z * (cap z * basisK d (size z))) :=
      (poly_cont _).measurable.mul (cap_meas.mul ((basisK_cont d).measurable.comp size_meas))
    apply ((hp.add hq).const_mul 2).mono' hm.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    have h := mul_nonneg (cap_pos z) (basisK_pos hd (size z)).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (poly_pos _ _) h)]
    simp only [Pi.add_apply,←add_mul,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (basisK_pos hd _).le
    apply mul_le_mul_of_nonneg_right _ (cap_pos _)
    unfold poly size
    rw [Polynomial.eval_add]
    linarith [parallelogram_law_with_norm ℝ (P.eval z) (Q.eval z),sq_nonneg ‖P.eval z-Q.eval z‖]
  | monomial n a =>
    refine (((radial_mean hd n).1.add (radial_mean hd (n+1)).1).const_mul (size a)).congr
      (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply,poly,Polynomial.eval_monomial,size_mul,cap]
    rw [show size (z^n) = size z ^ n from by rw [size,size,norm_pow,pow_right_comm],pow_succ]
    ring

def ceiling (a : ℝ) (b : ℂ) (z : ℂ) := exp (a*size z+2*‖b‖*‖z‖)

theorem majorant (ha : a < 1) (b : ℂ) :
    ∃ C d : ℝ, 0 < d ∧ ∀ z, ceiling a b z ≤ C * basisK d (size z) := by
  let δ := (1-a)/2
  have hd : 0 < δ := by unfold δ;linarith
  refine ⟨exp (‖b‖^2/δ) * δ⁻¹,δ⁻¹,by positivity,fun z => ?_⟩
  have hb : 2*‖b‖*‖z‖ ≤ ‖b‖^2 / δ + δ*size z := by
    rw [←sub_le_iff_le_add,le_div_iff₀ hd,size]
    nlinarith [sq_nonneg (‖b‖-δ*‖z‖)]
  rw [ceiling,basisK,one_div,inv_inv,←mul_assoc,mul_assoc _ δ⁻¹,
    inv_mul_cancel₀ hd.ne',mul_one,←exp_add]
  apply exp_le_exp.mpr
  unfold δ at *
  linarith

end CountingBounds.ShiftTest
end
