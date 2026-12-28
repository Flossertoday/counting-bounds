module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Prod
public import CountingBounds.Model.Likelihood

@[expose] public section

/-!
# Radial Gaussian test kernel
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {f g : ℕ → ℝ} {k l : ℝ → ℝ} {e : ℝ}

/-- Radial kernel and its planar heat generator. -/
def basisK (z x : ℝ) : ℝ := (1/z) * Real.exp (- (1/z - 1)*x)

end CountingBounds.PairTest
end

/-!
# Elementary operations on integrable real-valued tests
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f g : Ω → ℝ} {a b : ℝ}

/-- Signed scalar integrals are always accompanied by their integrability. -/
def Mean (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop :=
  Integrable f μ ∧ ∫ x, f x ∂μ = a

theorem Mean.sub (hf : Mean μ f a) (hg : Mean μ g b) :
    Mean μ (fun x => f x - g x) (a-b) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

theorem Mean.mul (hf : Mean μ f a) (c : ℝ) :
    Mean μ (fun x => c*f x) (c*a) :=
  ⟨hf.1.const_mul _,by rw [integral_const_mul,hf.2]⟩

theorem Mean.congr (hf : Mean μ f a) (h : ∀ x, f x = g x) (he : a = b) : Mean μ g b := by
  rw [←funext h,←he]
  exact hf

theorem Mean.of_nonneg (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : 0 ≤ a)
    (he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal a) :
    Mean μ f a := by
  have hi : Integrable f μ :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr
      (he.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hi.aestronglyMeasurable,
    he,ENNReal.toReal_ofReal ha]

end CountingBounds.PairTest
end

/-!
# Radial Gaussian tests realize geometric weights exactly
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

def law := (heat 1).map pack
def size (x : ℂ) := ‖x‖^2

@[fun_prop] theorem size_cont : Continuous size := continuous_norm.pow 2
@[fun_prop] theorem size_meas : Measurable size := size_cont.measurable
theorem size_pos (x : ℂ) : 0 ≤ size x := sq_nonneg _

@[fun_prop] theorem basisK_cont (z : ℝ) : Continuous (basisK z) := by unfold basisK; fun_prop
theorem basisK_pos (hz : 0 < z) (x : ℝ) : 0 < basisK z x := by unfold basisK; positivity

theorem law_formula {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂law) = ENNReal.ofReal (1/π) * ∫⁻ x, F x * density 1 x := by
  rw [law,lintegral_map hF pack_meas,pack_heat _ _ hF,mul_one]

theorem weighted_density (hz : 0 < z) (x : ℂ) :
    ENNReal.ofReal (basisK z (size x)) * density 1 x =
      ENNReal.ofReal (1/z) * density z x := by
  unfold Polar.density basisK size
  rw [ENNReal.ofReal_mul (by positivity),mul_assoc]
  change _ * (ex _ * _) = _
  rw [←ex_add]
  congr 2
  ring

theorem moment_formula (hz : 0 < z) (j : ℕ) :
    (∫⁻ x, ENNReal.ofReal (size x ^ j * basisK z (size x)) ∂law) =
      ENNReal.ofReal ((j.factorial:ℝ)*z^j) := by
  have hm : Measurable (fun x => ENNReal.ofReal (size x ^ j * basisK z (size x))) :=
    ((size_meas.pow_const _).mul ((basisK_cont z).measurable.comp size_meas)).ennreal_ofReal
  have hi (x : ℂ) :
      ENNReal.ofReal (size x ^ j * basisK z (size x)) * density 1 x =
        ENNReal.ofReal (1/z) * ((mag x)^j * density z x) := by
    rw [ENNReal.ofReal_mul (pow_nonneg (size_pos x) j),mul_assoc,weighted_density hz,
      ENNReal.ofReal_pow (size_pos x),mul_left_comm]
    rfl
  rw [law_formula hm]
  simp_rw [hi]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,radial hz,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp := Real.pi_pos
  rw [pow_succ]
  field_simp

theorem radial_mean (hz : 0 < z) (j : ℕ) :
    Mean law (fun x => size x ^ j * basisK z (size x)) ((j.factorial:ℝ)*z^j) :=
  Mean.of_nonneg ((size_meas.pow_const _).mul ((basisK_cont z).measurable.comp size_meas))
    (fun x => mul_nonneg (pow_nonneg (size_pos x) j) (basisK_pos hz _).le)
    (by positivity) (moment_formula hz j)

theorem plain_mean (j : ℕ) : Mean law (fun x => size x ^ j) (j.factorial:ℝ) := by
  simpa [basisK] using radial_mean one_pos j

end CountingBounds.PairTest
end

/-!
# Multiplicativity of the squared norm
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

theorem size_mul (x y : ℂ) : size (x*y) = size x * size y := by
  rw [size,size,size,norm_mul,mul_pow]

end CountingBounds.PairTest
end

/-!
# The reference complex Gaussian density
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

def pdf (z : ℂ) := ENNReal.ofReal (1/π) * Polar.density 1 z
@[fun_prop] theorem pdf_meas : Measurable pdf := by unfold pdf;fun_prop

theorem law_density : law = volume.withDensity pdf := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [law_formula hφ,lintegral_withDensity_eq_lintegral_mul _ pdf_meas hφ,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => by simp only [Pi.mul_apply,pdf];ac_rfl

end CountingBounds.PairTest
end

/-!
# Finite second moments and signed tests with at most quadratic growth
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {w : Ω → ℝ} {x : Ω → ℂ}
  {w' : Ω' → ℝ} {x' : Ω' → ℂ} {φ : ℂ → ℝ}

def cap (z : ℂ) := 1 + size z
@[fun_prop] theorem cap_cont : Continuous cap := by unfold cap;fun_prop
@[fun_prop] theorem cap_meas : Measurable cap := cap_cont.measurable
theorem cap_ge (z : ℂ) : 1 ≤ cap z := le_add_of_nonneg_right (size_pos z)
theorem cap_pos (z : ℂ) : 0 ≤ cap z := zero_le_one.trans (cap_ge z)

def small (φ : ℂ → ℝ) := Measurable φ ∧ ∃ C : ℝ, ∀ z, |φ z| ≤ C * cap z

structure Sample (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) : Prop where
  weight : Measurable w
  coord : Measurable x
  pos : ∀ ω, 0 ≤ w ω
  finite : Integrable (fun ω => w ω * cap (x ω)) μ

theorem Sample.plain (h : Sample μ w x) : Integrable w μ := by
  apply h.finite.mono' h.weight.aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.pos ω)]
    exact le_mul_of_one_le_right (h.pos ω) (cap_ge _)

theorem Sample.test_int (h : Sample μ w x) (hφ : small φ) :
    Integrable (fun ω => w ω * φ (x ω)) μ := by
  obtain ⟨hm,C,hC⟩ := hφ
  apply (h.finite.const_mul C).mono' (h.weight.mul (hm.comp h.coord)).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Pi.mul_apply,Function.comp_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.pos ω),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC _) (h.pos ω)

def poly (P : Polynomial ℂ) (z : ℂ) := size (P.eval z)
@[fun_prop] theorem poly_cont (P : Polynomial ℂ) : Continuous (poly P) :=
  size_cont.comp P.continuous
theorem poly_pos (P : Polynomial ℂ) (z : ℂ) : 0 ≤ poly P z := size_pos _

theorem poly_int (P : Polynomial ℂ) : Integrable (fun z => poly P z * cap z) law := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    apply ((hp.add hq).const_mul 2).mono'
      (((poly_cont _).mul cap_cont).measurable.aestronglyMeasurable)
    refine ae_of_all _ fun z => ?_
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (poly_pos _ _) (cap_pos _))]
    simp only [Pi.add_apply,←add_mul,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (cap_pos _)
    unfold poly size
    rw [Polynomial.eval_add]
    linarith [parallelogram_law_with_norm ℝ (P.eval z) (Q.eval z),sq_nonneg ‖P.eval z-Q.eval z‖]
  | monomial n a =>
    refine (((plain_mean n).1.add (plain_mean (n+1)).1).const_mul (size a)).congr
      (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply,poly,Polynomial.eval_monomial,size_mul,cap]
    rw [show size (z^n) = size z ^ n from by rw [size,size,norm_pow,pow_right_comm],pow_succ]
    ring

theorem poly_sample (P : Polynomial ℂ) : Sample law (poly P) id :=
  ⟨(poly_cont P).measurable,measurable_id,poly_pos P,poly_int P⟩

def Tests (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) : Prop := Sample μ w x ∧
  ∀ φ : ℂ → ℝ, small φ →
    (∀ P : Polynomial ℂ, 0 ≤ ∫ z, poly P z * φ z ∂law) → 0 ≤ ∫ ω, w ω * φ (x ω) ∂μ

end CountingBounds.PairTest
end

/-!
# Unnormalized mass and a quadratic test
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {w : Ω → ℝ} {x : Ω → ℂ}
  {w' : Ω' → ℝ} {x' : Ω' → ℂ} {φ : ℂ → ℝ}
variable {f : ℕ → ℝ} {k l : ℝ → ℝ} {e a r : ℝ} [SFinite μ]

def energy (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) := ∫ ω, w ω * size (x ω) ∂μ
def amount (μ : Measure Ω) (w : Ω → ℝ) := ∫ ω, w ω ∂μ

theorem small_size : small size :=
  ⟨size_meas,1,fun z => by
    rw [abs_of_nonneg (size_pos _),one_mul]
    exact le_add_of_nonneg_left zero_le_one⟩

end CountingBounds.PairTest
end
