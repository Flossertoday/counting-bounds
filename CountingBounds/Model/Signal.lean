module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Probability.BrownianMotion.Basic

@[expose] public section

/-!
# The squared norm and the free Gaussian heat kernel
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

abbrev Plane := ℝ × ℝ

def q (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2

theorem q_nonneg (z : Plane) : 0 ≤ q z := by unfold q; positivity

@[fun_prop] theorem continuous_q : Continuous q := by unfold q; fun_prop
@[fun_prop] theorem measurable_q : Measurable q := continuous_q.measurable

def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

@[fun_prop] theorem continuous_ex : Continuous ex := ENNReal.continuous_ofReal.comp Real.continuous_exp
@[fun_prop] theorem measurable_ex : Measurable ex := continuous_ex.measurable

theorem ex_pos (x : ℝ) : 0 < ex x := ENNReal.ofReal_pos.mpr (Real.exp_pos x)
theorem ex_lt (x : ℝ) : ex x < ∞ := ENNReal.ofReal_lt_top
@[simp] theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  rw [ex, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl
theorem ex_mono {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

def heat (h : ℝ) : Measure Plane :=
  (volume.prod volume).withDensity fun z =>
    ENNReal.ofReal (1 / (π * h)) * ex (- (1/h) * q z)

theorem gauss (b : ℝ) (hb : 0 < b) (w : Plane) :
    (∫⁻ z : Plane, ex (-b * q (z - w)) ∂(volume.prod volume)) =
      ENNReal.ofReal (π / b) := by
  rw [lintegral_sub_right_eq_self (fun z : Plane => ex (-b * q z)) w]
  let f := fun u : ℝ => ex (-b * u ^ 2)
  have hf : Measurable f := by unfold f; fun_prop
  have h : (∫⁻ u, f u) = ENNReal.ofReal (√(π / b)) := by
    unfold f ex
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
      (ae_of_all _ fun _ => (Real.exp_pos _).le), integral_gaussian]
  simp_rw [q, mul_add, ex_add]
  rw [lintegral_prod_mul hf.aemeasurable hf.aemeasurable, h,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (by positivity)]

end CountingBounds.Hidden
end

/-!
# A continuous signal with independent Gaussian increments
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

open ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}

structure Brownian (μ : Measure Ω) where
  Z : ℝ → Ω → Plane
  past : ℝ → MeasurableSpace Ω
  mono : Monotone past
  sub : ∀ s, past s ≤ m
  read : ∀ s, Measurable[past s] (Z s)
  paths : ∀ ω, Continuous (fun u => Z u ω)
  inc : ∀ s h : ℝ, 0 ≤ s → 0 < h →
    μ.map (fun ω => Z (s+h) ω - Z s ω) = heat h
  indep : ∀ s h : ℝ, 0 ≤ s → 0 < h →
    Indep (past s) (MeasurableSpace.comap (fun ω => Z (s+h) ω - Z s ω) inferInstance) μ

namespace Brownian
variable (B : Brownian μ)

@[fun_prop] theorem eval (s : ℝ) : Measurable (B.Z s) :=
  (B.read s).mono (B.sub s) le_rfl

theorem at_past {s t : ℝ} (hst : s ≤ t) : Measurable[B.past t] (B.Z s) :=
  (B.read s).mono (B.mono hst) le_rfl

variable [IsProbabilityMeasure μ]

end Brownian

end CountingBounds.Hidden
end

/-!
# A quadratic distance estimate
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

theorem distance_bound (x y : Plane) : q (x-y) ≤ 2*q x + 2*q y := by
  simp only [q, Prod.fst_sub, Prod.snd_sub]
  nlinarith [sq_nonneg (x.1+y.1), sq_nonneg (x.2+y.2)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → ℝ≥0∞}

end CountingBounds.Hidden
end

/-!
# Two independent Gaussian coordinates

Each Brownian coordinate is divided by √2. This gives the exact heat
density, with no law of the tilted process as an input.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

open ProbabilityTheory Set
open scoped NNReal

namespace Drivers

section
variable {A B C D E F : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F]

def weave (x : (A × B) × (C × D)) := ((x.1.1,x.2.1),(x.1.2,x.2.2))

@[fun_prop] theorem weave_meas : Measurable (weave (A := A) (B := B) (C := C) (D := D)) :=
  (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)

theorem weave_map (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d] :
    ((a.prod b).prod (c.prod d)).map weave = (a.prod c).prod (b.prod d) := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply weave_meas (hs.prod ht),Measure.prod_apply (weave_meas (hs.prod ht)),
    Measure.prod_prod, Measure.prod_apply hs, Measure.prod_apply ht]
  have he (x : A × B) : Prod.mk x ⁻¹' (weave ⁻¹' (s ×ˢ t)) =
      (Prod.mk x.1 ⁻¹' s) ×ˢ (Prod.mk x.2 ⁻¹' t) := by ext; rfl
  simp_rw [he,Measure.prod_prod]
  exact lintegral_prod_mul (measurable_measure_prodMk_left hs).aemeasurable
    (measurable_measure_prodMk_left ht).aemeasurable

theorem paired {μ : Measure E} {ν : Measure F} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : E → A} {g : E → B} {u : F → C} {v : F → D}
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v)
    (h : IndepFun f g μ) (k : IndepFun u v ν) :
    IndepFun (Prod.map f u) (Prod.map g v) (μ.prod ν) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (hf.prodMap hu).aemeasurable
    (hg.prodMap hv).aemeasurable).mpr
  rw [← Measure.map_prod_map _ _ hf hu, ← Measure.map_prod_map _ _ hg hv,
    ← weave_map,← h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    ← k.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable,
    Measure.map_prod_map _ _ (hf.prodMk hg) (hu.prodMk hv), Measure.map_map weave_meas
      ((hf.prodMk hg).prodMap (hu.prodMk hv))]
  rfl

end

def scaleCoord (x : ℝ) := (√2)⁻¹ * x

theorem scaled {h : ℝ} (hh : 0 < h) :
    (gaussianReal 0 h.toNNReal).map scaleCoord = gaussianReal 0 (h/2).toNNReal := by
  unfold scaleCoord
  rw [gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hh.le,
    Real.coe_toNNReal _ (by positivity : 0 ≤ h/2), inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem gaussian_product {h : ℝ} (hh : 0 < h) :
    (gaussianReal 0 (h/2).toNNReal).prod (gaussianReal 0 (h/2).toNNReal) = heat h := by
  have hn : (h/2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  rw [gaussianReal_of_var_ne_zero _ hn,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _), heat]
  congr 1
  ext1 z
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ex, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [gaussianPDFReal_def]
  simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ h/2),sub_zero,q]
  rw [mul_mul_mul_comm, ← mul_inv_rev,Real.mul_self_sqrt (by positivity), ← Real.exp_add]
  congr 1
  · field_simp
  · congr 1
    field_simp
    ring

end Drivers

end CountingBounds.Hidden
end

/-!
# Energy of a fixed command along a Brownian path
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Brownian
variable (B : Brownian μ)

def cost (A : ℝ → Plane) (s t : ℝ) (ω : Ω) :=
  ∫ x in s..s+t, q (B.Z x ω - A x)

theorem cost_past {A : ℝ → Plane} (hA : Measurable A) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable[B.past (s+t)] (B.cost A s t) := by
  let F := fun x : ℝ => B.Z (min x (s+t))
  have hm : Measurable[(B.past (s+t)).prod (inferInstance : MeasurableSpace ℝ)]
      (fun p : Ω × ℝ => q (F p.2 p.1 - A p.2)) := by
    have hZ : Measurable[(inferInstance : MeasurableSpace ℝ).prod (B.past (s+t))]
        (Function.uncurry F) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun ω => (B.paths ω).comp (continuous_id.min continuous_const))
        (fun x => B.at_past (min_le_right x _))
    exact measurable_q.comp ((hZ.comp measurable_swap).sub (hA.comp measurable_snd))
  let ν := volume.restrict (Set.Ioc s (s+t))
  have hi : Measurable[B.past (s+t)] (fun ω => ∫ x, q (F x ω - A x) ∂ν) := by
    let _ := B.past (s+t)
    exact (StronglyMeasurable.integral_prod_right (ν := ν)
      (f := fun ω x => q (F x ω - A x)) hm.stronglyMeasurable).measurable
  convert hi using 1
  ext ω
  rw [cost, intervalIntegral.integral_of_le (by linarith : s ≤ s+t)]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by simp [F, min_eq_left hx.2]

theorem cost_integrable {A : ℝ → Plane} (hA : Measurable A)
    {s t : ℝ} (ht : 0 ≤ t) (he : IntervalIntegrable (fun x => q (A x)) volume s (s+t))
    (ω : Ω) : IntervalIntegrable (fun x => q (B.Z x ω - A x)) volume s (s+t) := by
  have hz := (continuous_q.comp (B.paths ω)).intervalIntegrable s (s+t) (μ := volume)
  have hle : s ≤ s+t := by linarith
  have hi := (hz.const_mul 2).add (he.const_mul 2)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hi ⊢
  apply Integrable.mono' hi (measurable_q.comp ((B.paths ω).measurable.sub hA)).aestronglyMeasurable
  apply ae_of_all
  intro x
  change ‖q (B.Z x ω - A x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg _)]
  exact distance_bound _ _

end Brownian

end CountingBounds.Hidden
end

/-!
# The normalized signal from two standard real Brownian paths

The prior and the two drivers are sampled independently. Independence
of increments from the joint past is proved using the weak Markov
property for Mathlib Brownian motion and a product-measure calculation.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

open ProbabilityTheory Set
open scoped NNReal
namespace Drivers

/-- Canonical C₀ path space with its coordinate σ-field. -/
structure DriverPath where
  w : ℝ≥0 → ℝ
  cont : Continuous w
  start : w 0 = 0

instance : MeasurableSpace DriverPath := MeasurableSpace.comap DriverPath.w inferInstance

def coord (t : ℝ≥0) (x : DriverPath) := x.w t

theorem coord_meas (t : ℝ≥0) : Measurable (coord t) :=
  (measurable_pi_apply t).comp (show Measurable DriverPath.w from Measurable.of_comap_le le_rfl)

def history (s : ℝ≥0) (x : DriverPath) := fun t : Iic s => x.w t

theorem hist_meas (s : ℝ≥0) : Measurable (history s) :=
  .of_eval fun i => coord_meas i

def dx (s h : ℝ≥0) (x : DriverPath) := scaleCoord (x.w (s+h) - x.w s)

theorem dx_meas (s h : ℝ≥0) : Measurable (dx s h) :=
  measurable_const.mul ((coord_meas _).sub (coord_meas _))

variable {W : Measure DriverPath} (hw : IsBrownianReal coord W)
include hw in
theorem dx_law (s : ℝ≥0) {h : ℝ} (hh : 0 < h) :
    W.map (dx s h.toNNReal) = gaussianReal 0 (h/2).toNNReal := by
  have hm : Measurable scaleCoord := measurable_const.mul measurable_id
  have hx := (hw.toIsPreBrownianReal.shift s).hasLaw_eval h.toNNReal
  rw [← scaled hh, ← hx.map_eq, Measure.map_map hm
    (show Measurable (fun ω => coord (s + h.toNNReal) ω - coord s ω) from
      (coord_meas _).sub (coord_meas _))]
  rfl

include hw in
theorem dx_indep (s h : ℝ≥0) : IndepFun (history s) (dx s h) W := by
  have hm : Measurable (fun f : ℝ≥0 → ℝ => scaleCoord (f h)) :=
    measurable_const.mul (measurable_pi_apply h)
  exact (hw.toIsPreBrownianReal.indepFun_shift s).symm.comp measurable_id hm

abbrev Space := Plane × DriverPath × DriverPath
abbrev source (p : Measure Plane) (W : Measure DriverPath) := p.prod (W.prod W)

def signal (s : ℝ) (x : Space) : Plane :=
  x.1 + (scaleCoord (x.2.1.w s.toNNReal),scaleCoord (x.2.2.w s.toNNReal))

def memo (s : ℝ) := Prod.map (id : Plane → Plane)
  (Prod.map (history s.toNNReal) (history s.toNNReal))

theorem memo_meas (s : ℝ) : Measurable (memo s) :=
  measurable_id.prodMap ((hist_meas _).prodMap (hist_meas _))

abbrev past (s : ℝ) : MeasurableSpace Space := MeasurableSpace.comap (memo s) inferInstance

theorem knows (s : ℝ) : Measurable[past s] (memo s) := Measurable.of_comap_le le_rfl

theorem past_mono : Monotone past := by
  intro s t h
  have hst := Real.toNNReal_mono h
  let f : (Iic t.toNNReal → ℝ) → (Iic s.toNNReal → ℝ) :=
    fun g x => g ⟨x.1,x.2.trans hst⟩
  have hf : Measurable f := .of_eval fun _ => measurable_pi_apply _
  have hm : Measurable[past t] (memo s) :=
    (measurable_id.prodMap (hf.prodMap hf)).comp (knows t)
  exact hm.comap_le

theorem read (s : ℝ) : Measurable[past s] (signal s) := by
  let i : Iic s.toNNReal := ⟨_,le_rfl⟩
  have h := knows s
  exact h.fst.add ((measurable_const.mul ((measurable_pi_apply i).comp h.snd.fst)).prodMk
    (measurable_const.mul ((measurable_pi_apply i).comp h.snd.snd)))

theorem paths (x : Space) : Continuous fun s => signal s x := by
  have h₁ := x.2.1.cont.comp continuous_real_toNNReal
  have h₂ := x.2.2.cont.comp continuous_real_toNNReal
  exact continuous_const.add ((continuous_const.mul h₁).prodMk (continuous_const.mul h₂))

theorem delta {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (fun x : Space => signal (s+t) x - signal s x) =
      Prod.map (dx s.toNNReal t.toNNReal) (dx s.toNNReal t.toNNReal) ∘ Prod.snd := by
  ext x <;> simp [signal,dx,scaleCoord,Real.toNNReal_add hs ht.le] <;> ring

variable (p : Measure Plane) [IsProbabilityMeasure p] [IsProbabilityMeasure W]

include hw in
theorem inc {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    (source p W).map (fun x => signal (s+t) x - signal s x) = heat t := by
  rw [delta hs ht,← Measure.map_map ((dx_meas _ _).prodMap (dx_meas _ _)) measurable_snd,
    source,Measure.map_snd_prod,measure_univ,one_smul,
    ← Measure.map_prod_map _ _ (dx_meas _ _) (dx_meas _ _),dx_law hw _ ht,
    gaussian_product ht]

include hw in
theorem indep {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    Indep (past s) (MeasurableSpace.comap (fun x => signal (s+t) x - signal s x)
      inferInstance) (source p W) := by
  let a := s.toNNReal
  let b := t.toNNReal
  have h := paired (hist_meas a) (dx_meas a b) (hist_meas a) (dx_meas a b)
    (dx_indep hw a b) (dx_indep hw a b)
  have f : IndepFun (id : Plane → Plane) (fun _ => ()) p := indepFun_const_right _ _
  have he := paired measurable_id measurable_const ((hist_meas a).prodMap (hist_meas a))
    ((dx_meas a b).prodMap (dx_meas a b)) f h
  rw [delta hs ht]
  exact he.comp measurable_id measurable_snd

def planar (hw : IsBrownianReal coord W) (p : Measure Plane) [IsProbabilityMeasure p] : Brownian (source p W) where
  Z := signal
  past := past
  mono := past_mono
  sub := fun s => (memo_meas s).comap_le
  read := read
  paths := paths
  inc := fun _ _ => inc hw p
  indep := fun _ _ => indep hw p

theorem start (W : Measure DriverPath) [IsProbabilityMeasure W] (p : Measure Plane) :
    (source p W).map (signal 0) = p := by
  have he : signal 0 = Prod.fst := by
    ext x <;> simp [signal,DriverPath.start,scaleCoord]
  rw [he,source,Measure.map_fst_prod,measure_univ,one_smul]

end Drivers

end CountingBounds.Hidden
end

/-!
# Ordered arrival times and their likelihood
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

abbrev Record := Σ n : ℕ, Fin n → ℝ

def Ordered {n : ℕ} (s T : ℝ) (τ : Fin n → ℝ) : Prop :=
  StrictMono τ ∧ ∀ i, s < τ i ∧ τ i ≤ T

def Energy (A : ℝ → Plane) (s T : ℝ) :=
  IntervalIntegrable (fun u => q (A u)) volume s T

namespace Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : Brownian μ)

def marks {n : ℕ} (A : ℝ → Plane) (τ : Fin n → ℝ) (ω : Ω) :=
  ∏ i, ENNReal.ofReal (q (B.Z (τ i) ω - A (τ i)))

def likelihood {n : ℕ} (A : ℝ → Plane) (s T : ℝ) (τ : Fin n → ℝ) (ω : Ω) :=
  ex (-(∫ x in s..T, q (B.Z x ω - A x))) * B.marks A τ ω

variable [IsProbabilityMeasure μ]

end Brownian

end CountingBounds.Hidden
end
