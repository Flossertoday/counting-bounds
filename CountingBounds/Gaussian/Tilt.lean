module

public import CountingBounds.Certificate.Comparison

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

/-!
# Positivity of simultaneous finite truncations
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

def Positive (φ : ℂ → ℝ) :=
  ∀ P : Polynomial ℂ, 0 ≤ ∫ z, poly P z * φ z ∂law

def partialWeight (a : ℝ) (b : ℂ) (P : Polynomial ℂ) (n : ℕ) (z : ℂ) :=
  radial a n z * poly (analytic b n) z * poly P z

theorem partial_eval (a : ℝ) (b : ℂ) (P : Polynomial ℂ) (n : ℕ) (φ : ℂ → ℝ) (z : ℂ) :
    partialWeight a b P n z * φ z =
      ∑ i ∈ range n, a^i/(i.factorial : ℝ) *
        (poly (X^i * analytic b n * P) z * φ z) := by
  rw [partialWeight,radial,sum_mul,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [poly,eval_mul,eval_pow,eval_X,size_mul]
  simp only [size,norm_pow,mul_pow (a : ℝ)]
  rw [pow_right_comm ‖z‖ i 2]
  ring

theorem partial_good (ha : 0 ≤ a) (b : ℂ) (P : Polynomial ℂ) (n : ℕ)
    (hφ : small φ) (hp : Positive φ) :
    Integrable (fun z => partialWeight a b P n z * φ z) law ∧
      0 ≤ ∫ z, partialWeight a b P n z * φ z ∂law := by
  have hi (i : ℕ) (_ : i ∈ range n) :
      Integrable (fun z => a^i/(i.factorial : ℝ) *
        (poly (X^i * analytic b n * P) z * φ z)) law :=
    ((poly_sample _).test_int hφ).const_mul _
  simp_rw [partial_eval]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  apply sum_nonneg
  intro i _
  rw [integral_const_mul]
  exact mul_nonneg (by positivity) (hp _)

theorem partial_bound (ha : 0 ≤ a) (b : ℂ) (P : Polynomial ℂ) (n : ℕ) (z : ℂ) :
    |partialWeight a b P n z| ≤ ceiling a b z * poly P z := by
  obtain ⟨h₁,h₂⟩ := radial_range ha n z
  rw [partialWeight,abs_of_nonneg (mul_nonneg (mul_nonneg h₁ (poly_pos _ _))
    (poly_pos _ _)),ceiling,exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h₂ (analytic_bound b n z)
    (poly_pos _ _) (exp_pos _).le) (poly_pos _ _)

def tilt (a : ℝ) (b : ℂ) (P : Polynomial ℂ) (z : ℂ) :=
  exp (a*size z + 2*(b*z).re) * poly P z

theorem partial_lim (a : ℝ) (b : ℂ) (P : Polynomial ℂ) (z : ℂ) :
    Tendsto (fun n => partialWeight a b P n z) atTop (𝓝 (tilt a b P z)) := by
  rw [tilt,exp_add]
  exact ((radial_lim a z).mul (analytic_lim b z)).mul_const _

end CountingBounds.ShiftTest
end

/-!
# Gaussian tilt preserves the signed test inequality
-/

noncomputable section
namespace CountingBounds.ShiftTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Finset
variable {a d : ℝ} {b : ℂ} {φ : ℂ → ℝ}

theorem tilt_positive (ha : 0 ≤ a) (hu : a < 1) (b : ℂ) (P : Polynomial ℂ)
    (hφ : small φ) (hp : Positive φ) :
    0 ≤ ∫ z, tilt a b P z * φ z ∂law := by
  obtain ⟨C,d,hd,hC⟩ := majorant hu b
  obtain ⟨A,hA⟩ := hφ.2
  have hb (n : ℕ) (z : ℂ) :
      ‖partialWeight a b P n z * φ z‖ ≤
        (C*A) * (poly P z * (cap z * basisK d (size z))) := by
    have h₀ : 0 ≤ C * basisK d (size z) :=
      (exp_pos _).le.trans (hC z)
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul ((partial_bound ha b P n z).trans
      (mul_le_mul_of_nonneg_right (hC z) (poly_pos _ _))) (hA z)
      (abs_nonneg _) (mul_nonneg h₀ (poly_pos _ _))).trans_eq ?_
    ring
  have hi (n : ℕ) := partial_good ha b P n hφ hp
  refine ge_of_tendsto (tendsto_integral_of_dominated_convergence
    (fun z => (C*A) * (poly P z * (cap z * basisK d (size z))))
    (fun n => (hi n).1.aestronglyMeasurable)
    ((scaled_poly hd P).const_mul _) (fun n => ae_of_all _ (hb n))
    (ae_of_all _ fun z => (partial_lim a b P z).mul_const (φ z)))
    (Eventually.of_forall fun n => (hi n).2)

end CountingBounds.ShiftTest
end

/-!
# Change of variables from the projected direction to the normalized endpoint
-/

noncomputable section
namespace CountingBounds.ShiftTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Finset
variable {a d : ℝ} {b : ℂ} {φ : ℂ → ℝ}

open Polar

abbrev circ (t : ℝ) := (heat t).map pack

def gauss (t : ℝ) (z : ℂ) := ENNReal.ofReal (1/(π*t)) * Polar.density t z
@[fun_prop] theorem gauss_meas (t : ℝ) : Measurable (gauss t) := by unfold gauss;fun_prop

theorem circ_density (t : ℝ) : circ t = volume.withDensity (gauss t) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [circ,lintegral_map hφ pack_meas,pack_heat _ _ hφ,
    lintegral_withDensity_eq_lintegral_mul _ (gauss_meas _) hφ,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun z => by simp only [Pi.mul_apply,gauss];ac_rfl

theorem circ_integral (hd : 0 < d) (F : ℂ → ℝ) :
    (∫ z, F z ∂circ d) = (1/(π*d)) * ∫ z, exp (-(1/d)*size z)*F z := by
  have h (z : ℂ) : gauss d z < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ex_lt _)
  rw [circ_density,integral_withDensity_eq_integral_toReal_smul (gauss_meas _)
    (ae_of_all _ h),←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [gauss,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),Polar.density,ex,
    ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,mul_assoc,size]

theorem change (hd : 0 < d) (u : ℂ) (F : ℂ → ℝ) :
    (∫ z, F z ∂circ d⁻¹) = d * ∫ z, exp (size z-d*size (z-u))*F (z-u) ∂law := by
  change _ = d * ∫ z, exp (size z-d*size (z-u))*F (z-u) ∂circ 1
  rw [circ_integral (inv_pos.mpr hd),circ_integral one_pos,
    ←integral_sub_right_eq_self _ u,←mul_assoc,show 1/(π*d⁻¹) = d*(1/(π*1)) by
      have := pi_pos;field_simp]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [←mul_assoc,←exp_add,one_div,inv_inv]
  congr 2
  ring

end CountingBounds.ShiftTest
end

/-!
# Quadratic form of the no-event integral without any smoothness assumption on the command
-/

noncomputable section
namespace CountingBounds.ShiftTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Finset
variable {a d : ℝ} {b : ℂ} {φ : ℂ → ℝ}

variable {t s : ℝ} {h : ℝ → ℝ}

def path (G : ℝ → ℂ) (h : ℝ → ℝ) (s : ℝ) (z : ℂ) (u : ℝ) :=
  G u + ((√s * h u : ℝ) : ℂ) * z

def cost (G : ℝ → ℂ) (h : ℝ → ℝ) (s t : ℝ) (z : ℂ) :=
  ∫ u in (0:ℝ)..t, size (path G h s z u)

theorem point_identity (hs : 0 < s) (G : ℝ → ℂ) (h : ℝ → ℝ) (u : ℝ) (z : ℂ) :
    size (path G h s z u) = size (path G h s 0 u) + h u ^ 2 * (s * size z) +
      (size (path G h s 1 u) - size (path G h s 0 u) - h u ^ 2 * s) * z.re +
      (size (path G h s Complex.I u) - size (path G h s 0 u) - h u ^ 2 * s) * z.im := by
  simp only [path,size,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,
    Complex.zero_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  ring_nf
  rw [sq_sqrt hs.le]
  ring

theorem quadratic (hs : 0 < s) (hh : Continuous h) {G : ℝ → ℂ}
    (hi : ∀ z, IntervalIntegrable (fun u => size (path G h s z u)) volume 0 t) :
    ∃ b : ℂ, ∃ c : ℝ, ∀ z, cost G h s t z =
      c + s * (∫ u in (0:ℝ)..t, h u^2) * size z + 2 * (b*z).re := by
  let D := ∫ u in (0:ℝ)..t, h u^2
  let A (z) := cost G h s t z - cost G h s t 0 - D*s
  refine ⟨⟨A 1/2,-A Complex.I/2⟩,cost G h s t 0,fun z => ?_⟩
  have h₂ : IntervalIntegrable (fun u => h u ^ 2) volume 0 t := (hh.pow 2).intervalIntegrable (a := 0) (b := t) (μ := volume)
  have hk (w) := ((hi w).sub (hi 0)).sub (h₂.mul_const s)
  have he := congrArg (fun f : ℝ → ℝ => ∫ u in (0:ℝ)..t, f u)
    (funext fun u => point_identity hs G h u z)
  rw [intervalIntegral.integral_add (((hi 0).add (h₂.mul_const _)).add
    ((hk 1).mul_const _)) ((hk Complex.I).mul_const _),
    intervalIntegral.integral_add ((hi 0).add (h₂.mul_const _)) ((hk 1).mul_const _),
    intervalIntegral.integral_add (hi 0) (h₂.mul_const _)] at he
  simp only [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub ((hi _).sub (hi 0)) (h₂.mul_const _),
    intervalIntegral.integral_sub (hi _) (hi 0)] at he
  unfold A D cost
  rw [he,Complex.mul_re]
  dsimp
  ring

end CountingBounds.ShiftTest
end

/-!
# Positivity for a fixed residual path, arbitrary finite list of clicks, and fixed action
-/

noncomputable section
namespace CountingBounds.ShiftTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Finset
variable {a d : ℝ} {b : ℂ} {φ : ℂ → ℝ}

variable {t s : ℝ} {h : ℝ → ℝ}
open Polynomial
open scoped ComplexConjugate

def clicks (G : ℝ → ℂ) (h : ℝ → ℝ) (s : ℝ) (r : Record) : Polynomial ℂ :=
  ∏ i, (C (G (r.2 i)) + C ((√s * h (r.2 i) : ℝ) : ℂ) * X)

theorem clicks_eval (G : ℝ → ℂ) (h : ℝ → ℝ) (s : ℝ) (r : Record) (z : ℂ) :
    poly (clicks G h s r) z = ∏ i, size (path G h s z (r.2 i)) := by
  simp only [poly,clicks,Polynomial.eval_prod,eval_add,eval_mul,eval_X,eval_C,
    path,size,norm_prod,Finset.prod_pow]

theorem square_identity (d a c : ℝ) (u b z : ℂ) :
    size z - d*size (z-u) + -(c + a * size z + 2*(b*z).re) =
      (-c - d*size u) + ((1-(d+a))*size z + 2*(((d:ℂ)*conj u-b)*z).re) := by
  simp only [size,Complex.sq_norm,Complex.normSq_sub,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,
    Complex.conj_im]
  ring

theorem section_positive (hs : 0 < s) (ht : 0 ≤ t) (hd : 0 < d) (hh : Continuous h)
    (hbudget : d+s*(∫ u in (0:ℝ)..t, h u^2) ≤ 1) {G : ℝ → ℂ}
    (hi : ∀ z, IntervalIntegrable (fun u => size (path G h s z u)) volume 0 t)
    (u : ℂ) (r : Record) (hφ : small φ) (hp : Positive φ) :
    0 ≤ ∫ v, exp (-cost G h s t (v+u)) *
        (∏ i, size (path G h s (v+u) (r.2 i))) * φ (v+u) ∂circ d⁻¹ := by
  obtain ⟨b,c,hb⟩ := quadratic hs hh hi
  let a := s * ∫ u in (0:ℝ)..t, h u^2
  have ha : 0 ≤ a :=
    mul_nonneg hs.le (intervalIntegral.integral_nonneg ht fun u _ => sq_nonneg _)
  have hi' (z : ℂ) : exp (size z-d*size (z-u)) *
      (exp (-cost G h s t z) * (∏ i, size (path G h s z (r.2 i))) * φ z) =
      exp (-c-d*size u) *
        (tilt (1-(d+a)) ((d:ℂ)*conj u-b) (clicks G h s r) z * φ z) := by
    rw [hb z,←mul_assoc,←mul_assoc,←exp_add,square_identity,tilt,clicks_eval,exp_add]
    unfold a;ring
  rw [change hd u]
  simp only [sub_add_cancel,hi',integral_const_mul]
  exact mul_nonneg hd.le (mul_nonneg (exp_pos _).le (tilt_positive
    (sub_nonneg.mpr hbudget) (by change 1-(d+a) < 1;linarith) _ _ hφ hp))

end CountingBounds.ShiftTest
end
