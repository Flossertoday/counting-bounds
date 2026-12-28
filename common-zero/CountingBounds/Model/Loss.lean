module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import CountingBounds.Model.Solution

@[expose] public section

/-!
# Signal law when the starting point is zero
-/

noncomputable section
namespace CountingBounds.Early
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Set ProbabilityTheory
open scoped Classical

theorem heat_moment {t : ℝ} (ht : 0 < t) :
    (∫⁻ z, ex (q z / (2*t)) ∂heat t) = 2 := by
  have key (z : Plane) : -(1/t) * q z + q z / (2*t) = -(1/(2*t)) * q (z-0) := by
    rw [sub_zero]
    field_simp
    ring
  unfold heat
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply,mul_assoc,←ex_add,key]
  rw [lintegral_const_mul _ (by fun_prop),gauss _ (by positivity),←ENNReal.ofReal_mul (by positivity)]
  rw [show 1/(π*t)*(π/(1/(2*t))) = 2 by field_simp]
  norm_num

abbrev zeroLaw (W : Measure DriverPath) := source (Measure.dirac (0:Plane)) W

variable {W : Measure DriverPath} [IsProbabilityMeasure W] {t s : ℝ}

theorem at_zero (W : Measure DriverPath) [IsProbabilityMeasure W] :
    ∀ᵐ x ∂zeroLaw W, signal 0 x = 0 := by
  have h := Drivers.start W (Measure.dirac (0:Plane))
  have hm := (Drivers.read 0).mono (memo_meas 0).comap_le le_rfl
  refine (ae_map_iff hm.aemeasurable (measurableSet_singleton (0:Plane))).mp ?_
  rw [h]
  simp

theorem from_zero (hw : IsBrownianReal coord W) (ht : 0 < t) :
    (zeroLaw W).map (signal t) = heat t := by
  rw [← Drivers.inc hw (Measure.dirac (0:Plane)) le_rfl ht]
  apply Measure.map_congr
  filter_upwards [at_zero W] with x hx
  simp [hx]

theorem marginal (hw : IsBrownianReal coord W) (ht : 0 < t) (hs : t ≤ s) :
    (∫⁻ x, ex (q (signal t x)/(2*s)) ∂zeroLaw W) ≤ 2 := by
  have hm := (Drivers.read t).mono (memo_meas t).comap_le le_rfl
  rw [←lintegral_map (g := signal t) (f := fun z => ex (q z/(2*s)))
    (by fun_prop) hm,from_zero hw ht]
  refine (lintegral_mono ?_).trans (heat_moment ht).le
  exact fun z => ex_mono (div_le_div_of_nonneg_left (q_nonneg _) (by positivity)
    (by linarith))

end CountingBounds.Early
end

/-!
# The integrated intensity and the exponential tangent inequality
-/

noncomputable section
namespace CountingBounds.Early
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Set ProbabilityTheory
open scoped Classical

open Compensation

theorem tangent (x m : ℝ) : exp m * (x - m + 1) ≤ exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-m)) (exp_pos m).le
  rwa [←exp_add,add_sub_cancel] at h

theorem jensen {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ) (hg : Continuous g) (m : ℝ)
    (he : (∫ t in Ioc 0 s, g t) = s*m) :
    ENNReal.ofReal s * ex m ≤ ∫⁻ t in Ioc 0 s, ex (g t) := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Ioc 0 s) :=
    hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ha := hi hg
  have hb := hi (Real.continuous_exp.comp hg)
  have hh := integral_mono (hi (f := fun t => exp m * (g t-m+1)) (by fun_prop))
    hb (fun t => tangent (g t) m)
  change (∫ t in Ioc 0 s, exp m * (g t-m+1)) ≤ ∫ t in Ioc 0 s, exp (g t) at hh
  have hs' : IntegrableOn (fun t => g t - m) (Ioc 0 s) := ha.sub (integrable_const _)
  rw [integral_const_mul,integral_add hs' (integrable_const _),
    integral_sub ha (integrable_const _),he,setIntegral_const,setIntegral_const,
    Real.volume_real_Ioc_of_le hs.le,sub_zero,smul_eq_mul,smul_eq_mul] at hh
  unfold ex
  rw [←ofReal_integral_eq_lintegral_ofReal (f := fun t => exp (g t)) hb
    (ae_of_all _ fun _ => (exp_pos _).le),←ENNReal.ofReal_mul hs.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end CountingBounds.Early
end

/-!
# Integrability of the squared norm on a compact time interval
-/

noncomputable section
namespace CountingBounds.Cluster
open Filter Set
open scoped ENNReal Topology

open MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

def areaQ (a b : ℝ) (x : Space) := ∫ t in Ioc a b, q (signal t x)

theorem q_cont (x : Space) : Continuous (fun t => q (signal t x)) := continuous_q.comp (Drivers.paths x)

theorem q_int (a b : ℝ) (x : Space) : IntegrableOn (fun t => q (signal t x)) (Ioc a b) :=
  (q_cont x).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem areaQ_nonneg (a b : ℝ) (x : Space) : 0 ≤ areaQ a b x :=
  integral_nonneg fun _ => q_nonneg _

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} {N : Γ → Measure Plane}

end CountingBounds.Cluster
end

/-!
# Expected counts and admissibility on one window
-/

noncomputable section
namespace CountingBounds.Early
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Set ProbabilityTheory
open scoped Classical

open Compensation

variable {S : Type*} [MeasurableSpace S] {s : ℝ} {A : S × Record → ℝ → Plane}
    {f : (S × Record) × ℝ → ℝ≥0∞}
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {W : Measure DriverPath} [IsProbabilityMeasure W]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}

def cost (M : Measure (Space × S × Γ)) (Y : Space × S × Γ → Record) :=
  ∫⁻ x, (↑(Y x).1 : ℝ≥0∞) ∂M

def allowed (M : Measure (Space × S × Γ)) (N : Γ → Measure Plane) (s : ℝ)
    (A : S × Record → ℝ → Plane) (Y : Space × S × Γ → Record) :=
  Measurable[Canonical.predictable S] (Function.uncurry A) ∧ Measurable Y ∧
  (∀ᵐ x ∂M, Monotone (Y x).2 ∧
    ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 s ∧
      b.2 ∈ Ioc 0 (q (signal b.1 x.1 - A (x.2.1,Y x) b.1))}).map Prod.fst =
        ∑ i, Measure.dirac ((Y x).2 i)) ∧ cost M Y ≠ ∞

variable {M : Measure (Space × S × Γ)}

end CountingBounds.Early
end

/-!
# An integral bound for the exponential of an average
-/

noncomputable section
namespace CountingBounds.Cluster
open Filter Set
open scoped ENNReal Topology

open MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℝ} {f : Ω × ℝ → ℝ}

def integrated (d : ℝ) (f : Ω × ℝ → ℝ) (x : Ω) :=
  ∫ u in Ioc 0 d, f (x,u)

theorem average_exp (hd : 0 < d) (hm : Measurable f)
    (hc : ∀ x, Continuous (fun u => f (x,u))) {a C : ℝ} (ha : 0 < a)
    (hb : ∀ u ∈ Ioc 0 d, (∫⁻ x, ex (f (x,u) / a) ∂μ) ≤ ENNReal.ofReal C) :
    (∫⁻ x, ex (integrated d f x / (d*a)) ∂μ) ≤ ENNReal.ofReal C := by
  have hme : Measurable (fun p => ex (f p / a)) := measurable_ex.comp (hm.div_const a)
  have hj (x : Ω) : ENNReal.ofReal d * ex (integrated d f x / (d*a)) ≤
      ∫⁻ u in Ioc 0 d, ex (f (x,u)/a) := by
    apply jensen hd _ ((hc x).div_const a)
    rw [integrated,integral_div]
    field_simp
  let c := ENNReal.ofReal d
  have h : c * (∫⁻ x, ex (integrated d f x / (d*a)) ∂μ) ≤ c * ENNReal.ofReal C := by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono hj).trans ?_
    rw [lintegral_lintegral_swap hme.aemeasurable]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal C) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hb u hu
    · rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm]
  have hn := (ENNReal.ofReal_pos.mpr hd).ne'
  have hi := mul_le_mul_of_nonneg_left h (bot_le : 0 ≤ c⁻¹)
  rwa [←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top,one_mul,one_mul] at hi

end CountingBounds.Cluster
end

/-!
# The exact zero-command benchmark from independent Brownian coordinates
-/

noncomputable section
namespace CountingBounds.Early
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Set ProbabilityTheory
open scoped Classical

open Compensation

theorem coord_second {v : ℝ} (hv : 0 < v) :
    (∫⁻ x, ENNReal.ofReal (x^2) ∂gaussianReal 0 v.toNNReal) = ENNReal.ofReal v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v.toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simp only [integral_id_gaussianReal,sub_zero,coe_toNNReal _ hv.le] at h
  have hi := Integrable.of_integral_ne_zero (h.trans_ne hv.ne')
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),h]

theorem plane_second {t : ℝ} (ht : 0 < t) :
    (∫⁻ z, ENNReal.ofReal (q z) ∂heat t) = ENNReal.ofReal t := by
  have h := coord_second (show 0 < t/2 by positivity)
  rw [←gaussian_product ht]
  simp_rw [q,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rw [lintegral_add_left (by fun_prop)]
  let ν := gaussianReal 0 (t/2).toNNReal
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x^2)) := by fun_prop
  rw [←lintegral_map hm measurable_fst,←lintegral_map hm measurable_snd,
    Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,one_smul,h]
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

variable {W : Measure DriverPath} [IsProbabilityMeasure W] {s t : ℝ}

theorem zero_second (hw : IsBrownianReal coord W) (ht : 0 < t) :
    (∫⁻ x, ENNReal.ofReal (q (signal t x)) ∂zeroLaw W) = ENNReal.ofReal t := by
  have hm := (Drivers.read t).mono (memo_meas t).comap_le le_rfl
  rw [←lintegral_map (f := fun z => ENNReal.ofReal (q z)) (by fun_prop) hm,from_zero hw ht,
    plane_second ht]

theorem signal_cost (hw : IsBrownianReal coord W) (hs : 0 ≤ s) :
    (∫⁻ x, ∫⁻ t in Ioc 0 s, ENNReal.ofReal (q (signal t x)) ∂volume ∂zeroLaw W) =
      ENNReal.ofReal (s^2/2) := by
  have hm : Measurable (fun p : Space × ℝ => ENNReal.ofReal (q (signal p.2 p.1))) :=
    (measurable_q.comp (signal_meas.comp measurable_swap)).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine Eq.trans (lintegral_congr_ae (g := fun t => ENNReal.ofReal t) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using zero_second hw ht.1
  have hi : IntegrableOn (fun t : ℝ => t) (Ioc 0 s) :=
    continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1.le),
    ←intervalIntegral.integral_of_le hs,integral_id]
  norm_num

end CountingBounds.Early
end

/-!
# An exponential moment for the Brownian path energy
-/

noncomputable section
namespace CountingBounds.Cluster
open Filter Set
open scoped ENNReal Topology

open MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {t d : ℝ}

def radial (p : Space × ℝ) := q (signal p.2 p.1)

theorem read_signal (t : ℝ) : Measurable (signal t) :=
  (Drivers.read t).mono (memo_meas t).comap_le le_rfl

theorem radial_meas : Measurable radial := measurable_q.comp (signal_meas.comp measurable_swap)

theorem radial_average (hw : IsBrownianReal coord W) (ht : 0 < t) :
    (∫⁻ x, ex (areaQ 0 t x / (t*(2*t))) ∂zeroLaw W) ≤ 2 := by
  have h := average_exp ht radial_meas q_cont (show 0 < 2*t by positivity)
    (μ := zeroLaw W) (C := 2) (fun _ hu => by simpa [radial] using marginal hw hu.1 hu.2)
  simpa [integrated,radial,areaQ] using h

end CountingBounds.Cluster
end

/-!
# Measurability of integrated Brownian energy
-/

noncomputable section
namespace CountingBounds.Cluster
open Filter Set
open scoped ENNReal Topology

open MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {t d l : ℝ}

theorem integrated_meas {f : Space × ℝ → ℝ} (hf : Measurable f) (d : ℝ) :
    Measurable (integrated d f) := (StronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc 0 d)) (f := fun x u => f (x,u)) hf.stronglyMeasurable).measurable

theorem mean_meas (t : ℝ) : Measurable (areaQ 0 t) :=
  integrated_meas radial_meas t

end CountingBounds.Cluster
end

/-!
# Integrated intensity on a block
-/

noncomputable section
namespace CountingBounds.Probe
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Cluster

def spent (w : Space) (a : ℝ → Plane) (s t : ℝ) :=
  ∫⁻ u in Ioc s t, ENNReal.ofReal (q (signal u w - a u))

variable {w : Space} {a : ℝ → Plane} {s t T : ℝ}

end CountingBounds.Probe
end

/-!
# Integrating over a time interval
-/

noncomputable section
namespace CountingBounds.Early
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Set ProbabilityTheory
open scoped Classical

open Compensation

variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {P : Measure Γ} [IsProbabilityMeasure P] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {Y : Space × S × Γ → Record} {s T : ℝ} {A : S × Record → ℝ → Plane}
open Solve

theorem time_mass {M : Measure Plane} {r : Record} (he : M.map Prod.fst = onTime r.2) :
    M univ = r.1 := by
  rw [←onTime_mass r.2,←he,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]

end CountingBounds.Early
end

/-!
# Measurability of the accumulated loss
-/

noncomputable section
namespace CountingBounds.Probe
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early Cluster
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T d : ℝ}
    {e : Plane} {k n : ℕ}

def charge (T : ℝ) (A : S × Record → ℝ → Plane) (Y : Space × S × Γ → Record)
    (x : Space × S × Γ) := spent x.1 (A (x.2.1,Y x)) 0 T

end CountingBounds.Probe
end
