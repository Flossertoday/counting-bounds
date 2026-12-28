module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import CountingBounds.Model.Truncation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-!
# Exact radial moments of the unnormalized complex Gaussian
-/

noncomputable section
namespace CountingBounds.Polar
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

def pack : Plane → ℂ := Complex.measurableEquivRealProd.symm

@[fun_prop] theorem pack_meas : Measurable pack := Complex.measurableEquivRealProd.symm.measurable

@[simp] theorem pack_re (z : Plane) : (pack z).re = z.1 := rfl
@[simp] theorem pack_im (z : Plane) : (pack z).im = z.2 := rfl

@[simp] theorem pack_sub (z w : Plane) : pack (z-w) = pack z - pack w := rfl

theorem pack_q (z : Plane) : ‖pack z‖^2 = q z := by
  rw [Complex.sq_norm,Complex.normSq_apply,pack_re,pack_im,q,pow_two,pow_two]

def mag (z : ℂ) := ENNReal.ofReal (‖z‖^2)
@[fun_prop] theorem mag_meas : Measurable mag := by unfold mag;fun_prop

@[simp] theorem mag_mul (z w : ℂ) : mag (z*w) = mag z * mag w := by
  rw [mag,norm_mul,mul_pow,ENNReal.ofReal_mul (by positivity)]
  rfl

def density (t : ℝ) (x : ℂ) := ex (-(1/t)*‖x‖^2)

@[fun_prop] theorem density_meas (t : ℝ) : Measurable (density t) := by unfold density;fun_prop

theorem gamma_formula {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∫ z : ℂ, (‖z‖^2)^m * exp (-(1/t)*‖z‖^2) = π * t^(m+1) * m.factorial := by
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2*m:ℕ):ℝ))
    (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) (show 0 < 1/t by positivity)
  rw [show ((↑(2*m:ℕ):ℝ)+2)/2 = (m:ℝ)+1 by push_cast;ring,
    show -((↑(2*m:ℕ):ℝ)+2)/2 = -((m:ℝ)+1) by push_cast;ring,
    Real.Gamma_nat_eq_factorial, Real.rpow_neg (by positivity),
    ← Nat.cast_succ,Real.rpow_natCast,one_div,inv_pow,inv_inv,
    show 2*π/2=π by ring] at h
  simp only [Real.rpow_natCast,Real.rpow_two,pow_mul] at h
  simpa only [one_div] using h

theorem radial {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∫⁻ z : ℂ, (mag z)^m * density t z =
      ENNReal.ofReal (π*t^(m+1)*m.factorial) := by
  let f := fun z : ℂ => (‖z‖^2)^m * exp (-(1/t)*‖z‖^2)
  have hp : 0 < ∫ z : ℂ, f z := by
    unfold f
    rw [gamma_formula ht]
    positivity
  have hf : Integrable f := by
    by_contra h
    exact hp.ne' (integral_undef h)
  have h0 : 0 ≤ᵐ[volume] f := ae_of_all _ fun z => show 0 ≤ f z by unfold f;positivity
  rw [←gamma_formula ht,ofReal_integral_eq_lintegral_ofReal hf h0]
  apply lintegral_congr
  intro z
  unfold f
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
  rfl

end CountingBounds.Polar
end

/-!
# Uniform measure on the circle
-/

noncomputable section
namespace CountingBounds.Polar
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

def angleLaw : Measure ℝ := ENNReal.ofReal ((2*π)⁻¹) • volume.restrict (Ioc 0 (2*π))
def phase (θ : ℝ) := circleMap 0 1 θ

@[fun_prop] theorem phase_cont : Continuous phase := by unfold phase; fun_prop
@[fun_prop] theorem phase_meas : Measurable phase := phase_cont.measurable

@[simp] theorem phase_unit (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase]

instance : IsProbabilityMeasure angleLaw := by
  constructor
  rw [angleLaw,smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    smul_eq_mul,←ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ two_pi_pos.ne',
    ENNReal.ofReal_one]

theorem average (f : ℂ → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) :
    ∫⁻ θ, ENNReal.ofReal (f (phase θ)) ∂angleLaw =
      ENNReal.ofReal (circleAverage f 0 1) := by
  have hi : IntegrableOn (fun θ => f (phase θ)) (Ioc 0 (2*π)) :=
    (hf.comp phase_cont).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [angleLaw,lintegral_smul_measure,circleAverage_def,
    intervalIntegral.integral_of_le two_pi_pos.le,smul_eq_mul,smul_eq_mul,
    ENNReal.ofReal_mul (by positivity)]
  exact congrArg (ENNReal.ofReal ((2*π)⁻¹) * ·) (ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun θ => hn (phase θ))).symm

end CountingBounds.Polar
end

/-!
# Integrated loss of a deterministic control
-/

noncomputable section
namespace CountingBounds.Polar
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early Cluster
open scoped ComplexConjugate
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {t s : ℝ}

/-- Integrability is with respect to the deterministic time interval. -/
def useful (t : ℝ) (a : ℝ → Plane) :=
  Measurable a ∧ IntegrableOn (fun u => q (a u)) (Ioc 0 t)

def paid (t : ℝ) (a : ℝ → Plane) := ∫ u in Ioc 0 t, q (a u)
def cost (t : ℝ) (a : ℝ → Plane) (x : Space) :=
  ∫ u in Ioc 0 t, q (signal u x - a u)

end CountingBounds.Polar
end

/-!
# Circle averages of the weighted polynomial
-/

noncomputable section
namespace CountingBounds.Polar
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polynomial

theorem coeff_shift (p : Polynomial ℂ) (x : ℂ) (i : ℕ) :
    (p.comp (C x * X)).coeff i = p.coeff i * x^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      mul_pow,← map_pow,←mul_assoc,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

theorem mode_sum (p : Polynomial ℂ) (x : ℂ) :
    ∫⁻ θ, mag (p.eval (x * phase θ)) ∂angleLaw =
      ∑ i ∈ p.support, mag (p.coeff i) * (mag x)^i := by
  let r := p.comp (C x * X)
  have h : (∫⁻ θ, mag (r.eval (phase θ)) ∂angleLaw) =
      ENNReal.ofReal (∑ i ∈ r.support, ‖r.coeff i‖^2) := by
    rw [r.sum_sq_norm_coeff_eq_circleAverage]
    exact average _ (r.continuous.norm.pow 2) fun z => sq_nonneg _
  have hs : r.support ⊆ p.support := by
    intro i hi
    rw [mem_support_iff] at hi ⊢
    unfold r at hi
    rw [coeff_shift] at hi
    exact left_ne_zero_of_mul hi
  rw [Finset.sum_subset hs (fun i _ hi => by
    simp [notMem_support_iff.mp hi])] at h
  simp only [r,eval_comp,eval_mul,eval_C,eval_X,coeff_shift] at h
  rw [h,ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_mul,norm_pow,mul_pow,pow_right_comm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (sq_nonneg _)]
  rfl

end CountingBounds.Polar
end

/-!
# Complex rotations preserve the radial heat law
-/

noncomputable section
namespace CountingBounds.Polar
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

/-- Scalar multiplication by a unit complex number preserves Lebesgue area. -/
theorem spin_preserves (a : ℂ) (ha : ‖a‖ = 1) :
    MeasurePreserving (fun z : ℂ => z*a) := by
  let b : Circle := ⟨a,by simp [Submonoid.unitSphere,ha]⟩
  have h : (fun z : ℂ => z*a) = rotation b := by
    funext z
    exact mul_comm z a
  rw [h]
  exact LinearIsometryEquiv.measurePreserving _

theorem pack_preserves : MeasurePreserving pack :=
  Complex.volume_preserving_equiv_real_prod.symm

theorem pack_heat (t : ℝ) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (pack z) ∂heat t) =
      ENNReal.ofReal (1/(π*t)) * ∫⁻ z, f z * density t z := by
  unfold heat
  have hm : Measurable (fun z => f z * density t z) := hf.mul (density_meas t)
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable (fun z => f (pack z)) from hf.comp pack_meas),
    ←pack_preserves.lintegral_comp hm,
    ←lintegral_const_mul _ (show Measurable (fun z => f (pack z) * density t (pack z))
      from hm.comp pack_meas)]
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply,density,pack_q]
  ac_rfl

theorem spin_mean (t : ℝ) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z * density t z) =
      ∫⁻ z, (∫⁻ θ, f (z*phase θ) ∂angleLaw) * density t z := by
  have hm : Measurable (fun p : ℂ × ℝ => f (p.1*phase p.2) * density t p.1) :=
    (hf.comp (measurable_fst.mul (phase_meas.comp measurable_snd))).mul
      ((density_meas t).comp measurable_fst)
  have he (z : ℂ) := lintegral_mul_const (μ := angleLaw) (density t z)
    (show Measurable (fun θ => f (z*phase θ)) from hf.comp (measurable_const.mul phase_meas))
  simp_rw [←he]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have ke (c : ℝ≥0∞) : c = ∫⁻ _ : ℝ, c ∂angleLaw := by simp
  refine (ke _).trans ?_
  refine lintegral_congr fun θ => ?_
  have h := (spin_preserves _ (phase_unit θ)).lintegral_comp (hf.mul (density_meas t))
  simpa only [Pi.mul_apply,density,norm_mul,phase_unit,mul_one] using h.symm

end CountingBounds.Polar
end

/-!
# Likelihood evaluated on the signal path
-/

noncomputable section
namespace CountingBounds.Polar
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early Cluster
open scoped ComplexConjugate
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {t s : ℝ}

def score (t : ℝ) (r : Record) (a : ℝ → Plane) (x : Space) :=
  ex (-(cost t a x)) * ∏ i, ENNReal.ofReal (q (signal (r.2 i) x - a (r.2 i)))

end CountingBounds.Polar
end

/-!
# Radial weights after angular integration
-/

noncomputable section
namespace CountingBounds.Polar
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polynomial

def wt (t : ℝ) (p : Polynomial ℂ) (m : ℕ) :=
  ∫⁻ z, ((mag z)^m * mag (p.eval z)) * density t z

def term (t : ℝ) (i : ℕ) := ENNReal.ofReal (π*t^(i+1)*i.factorial)

theorem exact_modes {t : ℝ} (ht : 0 < t) (m : ℕ) (p : Polynomial ℂ) :
    wt t p m = ∑ i ∈ p.support, mag (p.coeff i) * term t (i+m) := by
  have hp : Measurable (fun z => mag (p.eval z)) := mag_meas.comp p.continuous.measurable
  unfold wt
  rw [spin_mean _ (fun z => (mag z)^m * mag (p.eval z)) ((mag_meas.pow_const m).mul hp)]
  have hk (z : ℂ) : (∫⁻ θ, (mag (z*phase θ))^m * mag (p.eval (z*phase θ)) ∂angleLaw) *
      density t z = ∑ i ∈ p.support, mag (p.coeff i) * ((mag z)^(i+m)*density t z) := by
    have he (θ : ℝ) : mag (phase θ) = 1 := by simp [mag]
    simp only [mag_mul,he,mul_one]
    rw [lintegral_const_mul _ (show Measurable (fun θ => mag (p.eval (z*phase θ))) from
      hp.comp (measurable_const.mul phase_meas)), mode_sum,
      Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add];ac_rfl
  simp_rw [hk]
  rw [lintegral_finsetSum _ (fun _ _ => by fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (show Measurable (fun z => mag z^(i+m)*density t z)
    from (mag_meas.pow_const (i+m)).mul (density_meas t)),radial ht]
  rfl

end CountingBounds.Polar
end

/-!
# Measurability of the likelihood
-/

noncomputable section
namespace CountingBounds.Polar
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early Cluster
open scoped ComplexConjugate
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {t s : ℝ}

theorem score_meas (t : ℝ) (r : Record) {a : ℝ → Plane} (ha : Measurable a) :
    Measurable (score t r a) := by
  have hc : Measurable (cost t a) :=
    (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 t))
      (f := fun x u => q (signal u x-a u)) (measurable_q.comp
        ((signal_meas.comp measurable_swap).sub (ha.comp measurable_snd))).stronglyMeasurable).measurable
  exact (measurable_ex.comp hc.neg).mul (Finset.measurable_prod _ fun _ _ =>
    (measurable_q.comp ((read_signal _).sub measurable_const)).ennreal_ofReal)

end CountingBounds.Polar
end

/-!
# The joint record and path likelihood for all nonnegative tests
-/

noncomputable section
namespace CountingBounds.Link
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {Ω S Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {P : Measure Γ} [IsProbabilityMeasure P] {N : Γ → Measure Plane} {T : ℝ}
    {B : Brownian μ} {a : Policy S} (H : Loop B a ρ P N T)

theorem joint_density (hn : Raw P N) :
    (trials μ ρ P).map (fun x => (H.data x,x.1)) =
      ((ρ.prod (reference T)).prod μ).withDensity (B.like a T) := by
  ext E hE
  let F := E.indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable F := measurable_const.indicator hE
  have hb : ∀ x, F x ≤ 1 := fun x => by
    simp only [F,Set.indicator_apply];split <;>simp
  have h : (∫⁻ x, F (H.data x,x.1) ∂trials μ ρ P) =
      ∫⁻ d, ∫⁻ w, F (d,w) * B.like a T (d,w) ∂μ ∂ρ.prod (reference T) :=
    (H.rebase hn).tests hn.scattered.unit hm hb
  have hm' := B.like_meas a T
  have he : Measurable (fun p => F p * B.like a T p) := hm.mul hm'
  have hi (M : Measure ((S × Record) × Ω)) : M E = ∫⁻ x, F x ∂M := by
    simp [F,lintegral_indicator_const hE]
  rw [hi,hi,lintegral_map hm (H.data_meas.prodMk measurable_fst),
    lintegral_withDensity_eq_lintegral_mul _ hm' hm]
  refine h.trans ?_
  rw [←lintegral_prod _ he.aemeasurable]
  exact lintegral_congr fun x => mul_comm _ _

theorem tests (hn : Raw P N) {F : (S × Record) × Ω → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F (H.data x,x.1) ∂trials μ ρ P) =
      ∫⁻ d, ∫⁻ w, F (d,w) * B.like a T (d,w) ∂μ ∂ρ.prod (reference T) := by
  have hm := B.like_meas a T
  have he : Measurable (fun p => F p * B.like a T p) := hf.mul hm
  rw [←lintegral_map hf (H.data_meas.prodMk measurable_fst),
    joint_density H hn,lintegral_withDensity_eq_lintegral_mul _ hm hf,
    ←lintegral_prod _ he.aemeasurable]
  exact lintegral_congr fun x => mul_comm _ _

end CountingBounds.Link
end

/-!
# Applicability of the path density to a bounded predictable action
-/

noncomputable section
namespace CountingBounds.Link
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early Polar
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T t u s : ℝ}

theorem good {a : ℝ → Plane} (ha : Measurable a) {n : ℕ} (hb : ∀ u, q (a u) ≤ n)
    (t : ℝ) : useful t a := by
  refine ⟨ha,Integrable.mono' (integrableOn_const (C := (n:ℝ)) (by rw [Real.volume_Ioc];finiteness))
    (measurable_q.comp ha).aestronglyMeasurable (ae_of_all _ fun u => ?_)⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (q_nonneg _)]
  exact hb u

end CountingBounds.Link
end

/-!
# Measurability of the terminal record
-/

noncomputable section
namespace CountingBounds.Link
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early Polar
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T t u s : ℝ}

    {Z : Space × S × Γ → Record} {g : ℝ → ℝ}

abbrev output (Y : Space × S × Γ → Record) (x : Space × S × Γ) := (x.2.1,Y x)

theorem output_meas (hy : Measurable Y) : Measurable (output Y) := measurable_snd.fst.prodMk hy

end CountingBounds.Link
end

/-!
# Sample space with an independent visible seed
-/

noncomputable section
namespace CountingBounds.Link
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early Polar
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T t u s : ℝ}

    {Z : Space × S × Γ → Record} {g : ℝ → ℝ}

    {G : ℝ → ℝ → ℝ}

abbrev Sample (S Γ : Type*) := Space × S × Γ

end CountingBounds.Link
end

/-!
# Joint measurability for the time integral of each accounting term
-/

noncomputable section
namespace CountingBounds.Link
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early Polar
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T t u s : ℝ}

    {Z : Space × S × Γ → Record} {g : ℝ → ℝ}

    {G : ℝ → ℝ → ℝ}

abbrev Charge := ℝ → (ℝ → Plane) → Space → ℝ≥0∞

def observed (f : Charge) (A : S × Record → ℝ → Plane)
    (Y : Sample S Γ → Record) (x : Sample S Γ) (t : ℝ) :=
  f t (A (output Y x)) x.1

def measurableCost (f : Charge) (A : S × Record → ℝ → Plane)
    (Y : Sample S Γ → Record) := Measurable (Function.uncurry (observed f A Y))

theorem timed_meas (hy : Measurable Y) :
    Measurable (fun p : Sample S Γ × ℝ => (output Y p.1,p.2)) :=
  ((output_meas hy).comp measurable_fst).prodMk measurable_snd

def loss (t : ℝ) (a : ℝ → Plane) (x : Space) := ENNReal.ofReal (q (signal t x - a t))

theorem loss_joint (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (hy : Measurable Y) : measurableCost loss A Y :=
  (measurable_q.comp ((signal_meas.comp (measurable_snd.prodMk measurable_fst.fst)).sub
    ((ha.mono Canonical.predictable_le le_rfl).comp (timed_meas hy)))).ennreal_ofReal

end CountingBounds.Link
end

/-!
# Physical loss and admissible count records
-/

noncomputable section
namespace CountingBounds.Link
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early Polar
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T t u s : ℝ}

    {Z : Space × S × Γ → Record} {g : ℝ → ℝ}

def squared (A : S × Record → ℝ → Plane) (Y : Sample S Γ → Record)
    (x : Sample S Γ) (u : ℝ) : ℝ :=
  ((Manuscript.state u x.1).1 - (A (x.2.1,Y x) u).1)^2 +
  ((Manuscript.state u x.1).2 - (A (x.2.1,Y x) u).2)^2

omit [MeasurableSpace S] [MeasurableSpace Γ] in
theorem squared_check (A : S × Record → ℝ → Plane) (Y : Sample S Γ → Record)
    (x : Sample S Γ) (u : ℝ) :
    squared A Y x u = q (signal u x.1 - A (x.2.1,Y x) u) := by
  rw [squared,Manuscript.state_check]
  rfl

def charge (M : Measure (Sample S Γ)) (s : ℝ) (A : S × Record → ℝ → Plane)
    (Y : Sample S Γ → Record) :=
  ∫⁻ x, ∫⁻ t in Ioc 0 s, ENNReal.ofReal (squared A Y x t) ∂volume ∂M

def reads (M : Measure (Sample S Γ)) (N : Γ → Measure Plane) (s : ℝ)
    (A : S × Record → ℝ → Plane) (Y : Sample S Γ → Record) : Prop :=
  Measurable[Canonical.predictable S] (Function.uncurry A) ∧ Measurable Y ∧
  (∀ᵐ x ∂M, Monotone (Y x).2 ∧
    ((N x.2.2).restrict {b | 0 < b.1 ∧ b.1 ≤ s ∧ 0 < b.2 ∧ b.2 ≤ squared A Y x b.1}).map
      Prod.fst = ∑ i, Measure.dirac ((Y x).2 i)) ∧
  charge M s A Y < ∞

end CountingBounds.Link
end

/-!
# A one-element seed space
-/

noncomputable section
namespace CountingBounds.Link
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
universe u v

variable {Γ : Type v} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {s b : ℝ} {k : ℕ} {G : ℝ → ℝ → ℝ}

abbrev emptySeed : Measure (ULift.{u} Unit) := Measure.dirac ⟨()⟩

end CountingBounds.Link
end
