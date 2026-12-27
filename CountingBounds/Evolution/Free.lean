module

public import CountingBounds.Gaussian.Endpoint

@[expose] public section

/-!
# A single Gaussian increment tested by a radial exponential
-/

noncomputable section
namespace CountingBounds.FreeHeat
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s t d u c z v : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

theorem probability (hd : 0 < d) : IsProbabilityMeasure (heat d) := by
  rw [←gaussian_product hd]
  infer_instance

theorem complete (hd : 0 < d) (hc : 0 ≤ c) (x y : ℝ) :
    -(1/d)*y^2 + -c*(x+y)^2 =
      -(c/(1+c*d))*x^2 + -((1+c*d)/d)*(y-(-(c*d/(1+c*d))*x))^2 := by
  have h : 0 < 1+c*d := by positivity
  field_simp
  ring

theorem bell_nn (hd : 0 < d) (hc : 0 ≤ c) (x : Plane) :
    (∫⁻ y, ex (-c*q (x+y)) ∂heat d) =
      ENNReal.ofReal (1/(1+c*d)) * ex (-(c/(1+c*d))*q x) := by
  have hp : 0 < 1+c*d := by positivity
  let w : Plane := (-(c*d/(1+c*d))*x.1,-(c*d/(1+c*d))*x.2)
  have he (y : Plane) :
      -(1/d)*q y + -c*q (x+y) =
        -(c/(1+c*d))*q x + -((1+c*d)/d)*q (y-w) := by
    simp only [q,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,w]
    linear_combination complete hd hc x.1 y.1 + complete hd hc x.2 y.2
  rw [heat,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply,mul_assoc,←ex_add,he]
  simp_rw [ex_add (-(c/(1+c*d))*q x)]
  rw [lintegral_const_mul _ (by fun_prop),lintegral_const_mul _ (by fun_prop),
    gauss _ (div_pos hp hd),mul_left_comm,←ENNReal.ofReal_mul (by positivity),mul_comm]
  congr 2
  field_simp

theorem bell (hd : 0 < d) (hc : 0 ≤ c) (x : Plane) :
    (∫ y, exp (-c*q (x+y)) ∂heat d) =
      1/(1+c*d) * exp (-(c/(1+c*d))*q x) :=
  (Mean.of_nonneg (μ := heat d) (by fun_prop) (fun _ => (exp_pos _).le)
    (by positivity) (by rw [ENNReal.ofReal_mul (by positivity)];exact bell_nn hd hc x)).2

theorem bell_minus (hd : 0 < d) (hc : 0 ≤ c) (x : Plane) :
    (∫ y, exp (-c*q (x-y)) ∂heat d) =
      1/(1+c*d) * exp (-(c/(1+c*d))*q x) := by
  have he (v : Plane) : q (-v) = q v := by simp [q]
  have hf (y : Plane) : q (x-y) = q (-x+y) := by rw [←he (x-y)];congr 1;abel
  simp_rw [hf]
  rw [bell hd hc,he]

end CountingBounds.FreeHeat
end

/-!
# Independence from the full joint past of two signal paths
-/

noncomputable section
namespace CountingBounds.FreeHeat
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s t d u c z v : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω]
abbrev pairedPast (u : ℝ) := MeasurableSpace.comap (Prod.map (memo u) (memo u)) inferInstance

theorem fst (u : ℝ) : @Measurable Twins Space (pairedPast u) (past u) Prod.fst := by
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨_,measurable_fst hA,rfl⟩
theorem snd (u : ℝ) : @Measurable Twins Space (pairedPast u) (past u) Prod.snd := by
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨_,measurable_snd hA,rfl⟩

theorem past_sub (u : ℝ) : pairedPast u ≤ (inferInstance : MeasurableSpace Twins) :=
  ((memo_meas u).prodMap (memo_meas u)).comap_le

theorem lift {F : Space → Ω} (hm : Measurable[past u] F) :
    Measurable[pairedPast u] (fun x => (F x.1,F x.2)) :=
  (hm.comp (fst u)).prodMk (hm.comp (snd u))

theorem separate_past (u : ℝ) : Measurable[pairedPast u] (separate u) :=
  ((lift (Drivers.read u)).fst).sub (lift (Drivers.read u)).snd

@[fun_prop] theorem separate_meas (u : ℝ) : Measurable (separate u) :=
  (separate_past u).mono (past_sub u) le_rfl

def step (u d : ℝ) (ω : Space) := signal (u+d) ω - signal u ω

@[fun_prop] theorem step_meas (u d : ℝ) : Measurable (step u d) :=
  (Cluster.read_signal _).sub (Cluster.read_signal _)

abbrev law (p : Measure Plane) (W : Measure DriverPath) := (source p W).prod (source p W)

theorem delta_law (hw : IsBrownianReal coord W) (p : Measure Plane) [IsProbabilityMeasure p]
    (hu : 0 ≤ u) (hd : 0 < d) :
    (law p W).map (Prod.map (step u d) (step u d)) = (heat d).prod (heat d) := by
  rw [law,←Measure.map_prod_map _ _ (step_meas _ _) (step_meas _ _)]
  exact congrArg₂ Measure.prod (inc hw p hu hd) (inc hw p hu hd)

theorem fresh (hw : IsBrownianReal coord W) (hu : 0 ≤ u) (hd : 0 < d)
    {G : Twins → Ω} (hg : Measurable[pairedPast u] G) :
    IndepFun G (Prod.map (step u d) (step u d)) (law p W) := by
  have hi : IndepFun (memo u) (step u d) (source p W) := indep hw p hu hd
  exact indep_of_indep_of_le_left
    (paired (memo_meas u) (step_meas u d) (memo_meas u) (step_meas u d) hi hi) hg.comap_le

end CountingBounds.FreeHeat
end

/-!
# Two independent increments and the free semigroup
-/

noncomputable section
namespace CountingBounds.FreeHeat
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s t d u c z v : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

theorem twice_bell (hd : 0 < d) (hc : 0 ≤ c) (x : Plane) :
    (∫ p, exp (-c*q (x+p.1-p.2)) ∂(heat d).prod (heat d)) =
    1/(1+2*c*d) * exp (-(c/(1+2*c*d))*q x) := by
  have := probability hd
  have hp : 0 < 1+c*d := by positivity
  have hq : 0 < 1+2*c*d := by positivity
  have hi : Integrable (fun p : Plane × Plane => exp (-c*q (x+p.1-p.2)))
      ((heat d).prod (heat d)) := by
    apply (integrable_const 1).mono' (by fun_prop)
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (q_nonneg _))
  rw [integral_prod _ hi]
  simp_rw [bell_minus hd hc]
  rw [integral_const_mul,bell hd (div_nonneg hc hp.le),←mul_assoc]
  have he : 1+c/(1+c*d)*d = (1+2*c*d)/(1+c*d) := by field_simp;ring
  rw [he,show c/(1+c*d)/((1+2*c*d)/(1+c*d)) = c/(1+2*c*d) by field_simp]
  congr 1
  field_simp

def evolve (z s v d : ℝ) :=
  let c := 1/z-1
  let B := 1+c*d/s
  (1/z) * (1/B * exp (-(c*v)/B))

theorem c_pos (hz : 0 < z) (hu : z ≤ 1) : 0 ≤ 1/z-1 :=
  sub_nonneg.mpr ((le_div_iff₀ hz).mpr (by linarith))

theorem evolve_zero (z s v : ℝ) : evolve z s v 0 = basisK z v := by
  simp [evolve,basisK]
  left;ring

theorem evolve_step (hd : 0 < d) (hs : 0 < s) (hz : 0 < z) (hu : z ≤ 1) (x : Plane) :
    (∫ p, basisK z (q (x+p.1-p.2)/(2*s)) ∂(heat d).prod (heat d)) =
      evolve z s (q x/(2*s)) d := by
  let c := 1/z-1
  have hc : 0 ≤ c := c_pos hz hu
  have he (v : ℝ) : -c*(v/(2*s)) = -(c/(2*s))*v := by ring
  have hp : 1+2*(c/(2*s))*d = 1+c*d/s := by ring
  have hr (p : Plane × Plane) : basisK z (q (x+p.1-p.2)/(2*s)) =
      (1/z)*exp (-(c/(2*s))*q (x+p.1-p.2)) := by rw [basisK,←he]
  simp_rw [hr]
  rw [integral_const_mul,twice_bell hd (show 0 ≤ c/(2*s) by positivity),hp]
  unfold evolve
  dsimp only [c]
  congr 3
  ring

end CountingBounds.FreeHeat
end

/-!
# Uniform bounds and continuous kernel averages for integrable weights
-/

noncomputable section
namespace CountingBounds.FreeHeat
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s t d u c z v : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

variable {ν : Measure Twins}

@[fun_prop] theorem spread_meas (s t : ℝ) : Measurable (spread s t) :=
  (measurable_q.comp (separate_meas _)).div_const _

theorem spread_pos (hs : 0 < s) (t : ℝ) (x : Twins) : 0 ≤ spread s t x :=
  div_nonneg (q_nonneg _) (by positivity)

theorem spread_cont (s : ℝ) (x : Twins) : Continuous (fun t => spread s t x) :=
  (continuous_q.comp ((Drivers.paths x.1).sub (Drivers.paths x.2))).div_const _

theorem kernel_meas (hk : Continuous k) (s t : ℝ) : Measurable (kernel s k t) :=
  hk.measurable.comp (spread_meas s t)

theorem kernel_cont (hk : Continuous k) (s : ℝ) (x : Twins) :
    Continuous (fun t => kernel s k t x) := hk.comp (spread_cont s x)

theorem bound (hs : 0 < s) (hb : safe k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |kernel s k t x| ≤ C := by
  obtain ⟨C,hc,h⟩ := hb
  exact ⟨C,hc,fun t x => h _ (spread_pos hs t x)⟩

theorem weighted_int (hg : Integrable g ν) (hs : 0 < s) (hk : Continuous k) (hb : safe k)
    (t : ℝ) : Integrable (fun x => g x * kernel s k t x) ν := by
  obtain ⟨C,_,hC⟩ := bound hs hb
  refine (hg.abs.mul_const C).mono' (hg.aestronglyMeasurable.mul
    (kernel_meas hk _ _).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  change ‖g x * kernel s k t x‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)

theorem weighted_cont (hg : Integrable g ν) (hs : 0 < s) (hk : Continuous k) (hb : safe k) :
    Continuous (fun t => ∫ x, g x * kernel s k t x ∂ν) := by
  obtain ⟨C,_,hC⟩ := bound hs hb
  apply continuous_of_dominated (fun t => (weighted_int hg hs hk hb t).aestronglyMeasurable)
    _ (hg.abs.mul_const C)
  · exact ae_of_all _ fun x => continuous_const.mul (kernel_cont hk s x)
  · intro t
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hC _ _) (abs_nonneg _)

end CountingBounds.FreeHeat
end

/-!
# A uniform bound for the right difference quotients of the heat kernel
-/

noncomputable section
namespace CountingBounds.FreeHeat
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s t d u c z v : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

def speed (z s v d : ℝ) :=
  let c := 1/z-1
  let B := 1+c*d/s
  ((1/z)*(c/s)) / B^2 * ((c*v/B-1)*exp (-(c*v)/B))

theorem evolve_deriv (hz : 0 < z) (hu : z ≤ 1) (hs : 0 < s) (v : ℝ) (hd : 0 ≤ d) :
    HasDerivAt (evolve z s v) (speed z s v d) d := by
  let c := 1/z - 1
  let B := fun r => 1+c*r/s
  have hc : 0 ≤ c := c_pos hz hu
  have hB : 0 < B d := by unfold B;positivity
  have h : HasDerivAt B (c/s) d := by
    simpa only [mul_one] using ((((hasDerivAt_id' d).const_mul c).div_const s).const_add 1)
  have h₁ := (hasDerivAt_const d (1:ℝ)).div h hB.ne'
  have h₂ := ((hasDerivAt_const d (-(c*v))).div h hB.ne').exp
  have h₃ := (h₁.mul h₂).const_mul (1/z)
  convert h₃ using 1
  · rfl
  change ((1/z)*(c/s)) / (B d)^2 * ((c*v/(B d)-1)*exp (-(c*v)/(B d))) = _
  simp only [Pi.div_apply]
  field_simp
  ring

theorem speed_zero (z s v : ℝ) : speed z s v 0 = basisL z v / s := by
  unfold speed basisL basisK
  simp only [mul_zero,zero_div,add_zero,one_pow,div_one,neg_mul]
  ring

theorem damp {x : ℝ} (hx : 0 ≤ x) : |(x-1)*exp (-x)| ≤ 1 := by
  rw [abs_mul,abs_of_pos (exp_pos _),Real.exp_neg,←div_eq_mul_inv,
    div_le_one (exp_pos _),abs_le]
  constructor <;>linarith [Real.add_one_le_exp x]

theorem speed_le (hz : 0 < z) (hu : z ≤ 1) (hs : 0 < s) (hv : 0 ≤ v)
    (hd : 0 ≤ d) : |speed z s v d| ≤ 1/z * ((1/z-1)/s) := by
  let c := 1/z - 1
  let B := 1+c*d/s
  have hc : 0 ≤ c := c_pos hz hu
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hb := zero_lt_one.trans_le hB
  change |1/z * (c/s)/B^2 * ((c*v/B-1)*exp (-(c*v)/B))| ≤ _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/z * (c/s)/B^2),neg_div]
  exact (mul_le_of_le_one_right (by positivity) (damp (by positivity))).trans
    (div_le_self (by positivity) (one_le_pow₀ hB))

theorem slope_le (hz : 0 < z) (hu : z ≤ 1) (hs : 0 < s) (hv : 0 ≤ v)
    (hd : 0 < d) : |slope (evolve z s v) 0 d| ≤ 1/z * ((1/z-1)/s) := by
  obtain ⟨u,hu',he⟩ := exists_hasDerivAt_eq_slope (evolve z s v) (speed z s v) hd
    (fun _ h => (evolve_deriv hz hu hs v h.1).continuousAt.continuousWithinAt)
    (fun _ h => evolve_deriv hz hu hs v h.1.le)
  rw [slope_def_field,←he]
  exact speed_le hz hu hs hv hu'.1.le

end CountingBounds.FreeHeat
end

/-!
# Free Gaussian averaging conditional on both past paths
-/

noncomputable section
namespace CountingBounds.FreeHeat
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s t d u c z v : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

@[fun_prop] theorem evolve_meas (z s d : ℝ) : Measurable (fun v => evolve z s v d) := by
  unfold evolve;fun_prop

theorem forecast (hw : IsBrownianReal coord W) (ht : 0 ≤ t) (hs : 0 < s)
    (hz : 0 < z) (hu : z ≤ 1) (hd : 0 < d) (hg : Measurable[pairedPast t] g)
    (hi : Integrable g (law p W)) :
    (∫ x, g x * kernel s (basisK z) (t+d) x ∂law p W) =
      ∫ x, g x * evolve z s (spread s t x) d ∂law p W := by
  let X := fun x => (g x,separate t x)
  let Y := Prod.map (step t d) (step t d)
  let F := fun a : (ℝ × Plane) × Plane × Plane =>
    a.1.1 * basisK z (q (a.1.2+a.2.1-a.2.2)/(2*s))
  have hx : Measurable[pairedPast t] X := hg.prodMk (separate_past _)
  have hx' := hx.mono (past_sub t) le_rfl
  have hy : Measurable Y := (step_meas _ _).prodMap (step_meas _ _)
  have hf : Measurable F := measurable_fst.fst.mul ((basisK_cont _).measurable.comp
    ((measurable_q.comp ((measurable_fst.snd.add measurable_snd.fst).sub
      measurable_snd.snd)).div_const _))
  have hm : MeasurePreserving (fun x => (X x,Y x)) (law p W)
      (((law p W).map X).prod ((heat d).prod (heat d))) := by
    refine ⟨hx'.prodMk hy,?_⟩
    rw [(fresh hw ht hd hx).map_prod_eq_prod_map_map hx'.aemeasurable hy.aemeasurable,
      delta_law hw p ht hd]
  have he : (fun x => g x * kernel s (basisK z) (t+d) x) =
      F ∘ (fun x => (X x,Y x)) := by
    funext x
    have he' : separate t x + step t d x.1-step t d x.2 = separate (t+d) x := by
      unfold separate step;abel
    simp only [Function.comp_apply,F,X,Y,Prod.map,he',kernel,spread]
  have hg' : Integrable F (((law p W).map X).prod ((heat d).prod (heat d))) := by
    rw [←hm.integrable_comp hf.aestronglyMeasurable,←he]
    exact weighted_int hi hs (basisK_cont _) (kernel_bounded hz hu).1 _
  have := probability hd
  rw [show (∫ x, g x * kernel s (basisK z) (t+d) x ∂law p W) =
      ∫ x, F x ∂((law p W).map X).prod ((heat d).prod (heat d)) by
        rw [←hm.map_eq,integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
        exact congrArg (fun f => ∫ x, f x ∂law p W) he,
    integral_prod _ hg']
  have h₁ (x : ℝ × Plane) : (∫ y, F (x,y) ∂(heat d).prod (heat d)) =
      x.1 * evolve z s (q x.2/(2*s)) d := by
    dsimp only [F]
    rw [integral_const_mul,evolve_step hd hs hz hu]
  simp_rw [h₁]
  exact integral_map (f := fun x => x.1 * evolve z s (q x.2/(2*s)) d) hx'.aemeasurable
    (measurable_fst.mul ((evolve_meas z s d).comp
    ((measurable_q.comp measurable_snd).div_const _))).aestronglyMeasurable

end CountingBounds.FreeHeat
end

/-!
# Bringing the difference quotient inside the free expectation
-/

noncomputable section
namespace CountingBounds.FreeHeat
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s t d u c z v : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

def avg (ν : Measure Twins) (g : Twins → ℝ) (s : ℝ) (k : ℝ → ℝ) (t : ℝ) :=
  ∫ x, g x * kernel s k t x ∂ν

theorem evolve_le (hz : 0 < z) (hu : z ≤ 1) (hs : 0 < s) (hd : 0 ≤ d) (hv : 0 ≤ v) :
    |evolve z s v d| ≤ 1/z := by
  let c := 1/z-1
  have hc : 0 ≤ c := c_pos hz hu
  have hm : 1 ≤ 1+c*d/s := le_add_of_nonneg_right (by positivity)
  change |1/z * (1/(1+c*d/s) * exp (-(c*v)/(1+c*d/s)))| ≤ _
  rw [abs_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left
    (exp_pos _).le (div_le_self zero_le_one hm)).trans ?_)
  exact exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))

theorem slope_avg (hw : IsBrownianReal coord W) (ht : 0 ≤ t) (hs : 0 < s)
    (hz : 0 < z) (hu : z ≤ 1) (hg : Measurable[pairedPast t] g)
    (hi : Integrable g (law p W)) (hd : t < d) :
    slope (avg (law p W) g s (basisK z)) t d =
      ∫ x, g x * slope (evolve z s (spread s t x)) 0 (d-t) ∂law p W := by
  let F := fun x => g x * evolve z s (spread s t x) (d-t)
  have hf : Measurable F := (hg.mono (past_sub t) le_rfl).mul
    ((evolve_meas _ _ _).comp (spread_meas _ _))
  have hI : Integrable F (law p W) := by
    apply (hi.abs.mul_const (1/z)).mono' hf.aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (evolve_le hz hu hs (sub_nonneg.mpr hd.le) (spread_pos hs _ _)) (abs_nonneg _)
  have he := forecast hw ht hs hz hu (sub_pos.mpr hd) hg hi
  rw [show t+(d-t)=d by ring] at he
  rw [slope_def_field,avg,avg,he]
  change ((∫ x, F x ∂law p W) - _) / _ = _
  rw [
    ←integral_sub hI (weighted_int hi hs (basisK_cont z) (kernel_bounded hz hu).1 _),
    ←integral_div]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [F,slope_def_field,sub_zero,evolve_zero,kernel]
    ring)

end CountingBounds.FreeHeat
end

/-!
# The right derivative of the free average is the averaged radial generator
-/

noncomputable section
namespace CountingBounds.FreeHeat
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s t d u c z v : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

theorem slope_point (hz : 0 < z) (hu : z ≤ 1) (hs : 0 < s) (v t : ℝ) :
    Tendsto (fun d => slope (evolve z s v) 0 (d-t)) (𝓝[>] t) (𝓝 (basisL z v / s)) := by
  have h := (evolve_deriv hz hu hs v (show (0:ℝ) ≤ 0 from le_rfl)).hasDerivWithinAt (s := Ioi (0:ℝ))
  rw [speed_zero,hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
  have hd : Tendsto (fun d => d-t) (𝓝[>] t) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [sub_self] using
      (show Tendsto (fun d : ℝ => d-t) (𝓝[>] t) (𝓝 (t-t)) from
        (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t),?_⟩
    filter_upwards [self_mem_nhdsWithin] with d hd using sub_pos.mpr hd
  exact h.comp hd

theorem atom_derivative (hw : IsBrownianReal coord W) (ht : 0 ≤ t) (hs : 0 < s)
    (hz : 0 < z) (hu : z ≤ 1) (hg : Measurable[pairedPast t] g)
    (hi : Integrable g (law p W)) :
    HasDerivWithinAt (avg (law p W) g s (basisK z))
      (avg (law p W) g s (basisL z) t / s) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  let F := fun d (x : Twins) => g x * slope (evolve z s (spread s t x)) 0 (d-t)
  let C := 1/z * ((1/z-1)/s)
  have hme (d : ℝ) : Measurable (F d) := by
    simp only [F,slope_def_field]
    exact (hg.mono (past_sub _) le_rfl).mul
      ((((evolve_meas _ _ _).comp (spread_meas _ _)).sub
        ((evolve_meas _ _ _).comp (spread_meas _ _))).div_const _)
  have hbd : ∀ᶠ d in 𝓝[>] t, ∀ᵐ x ∂law p W, ‖F d x‖ ≤ |g x| * C := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact ae_of_all _ fun x => by
      dsimp only [F]
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (slope_le hz hu hs (spread_pos hs _ _) (sub_pos.mpr hd))
        (abs_nonneg _)
  have h := tendsto_integral_filter_of_dominated_convergence (fun x => |g x| * C)
    (F := F) (f := fun x => g x * (basisL z (spread s t x)/s))
    (Eventually.of_forall fun d => (hme d).aestronglyMeasurable) hbd (hi.abs.mul_const C)
    (ae_of_all _ fun x => (slope_point hz hu hs _ _).const_mul (g x))
  simp only [←mul_div_assoc,integral_div] at h
  exact h.congr' (by
    filter_upwards [self_mem_nhdsWithin] with d hd using (slope_avg hw ht hs hz hu hg hi hd).symm)

end CountingBounds.FreeHeat
end

/-!
# Free evolution at deterministic times for any past-measurable multiplier
-/

noncomputable section
namespace CountingBounds.FreeHeat
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s t d u c z v : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

theorem monotone : Monotone pairedPast := by
  intro a b hab
  exact (lift ((Drivers.knows a).mono (past_mono hab) le_rfl)).comap_le

theorem avg_add {ν : Measure Twins} (hi : Integrable g ν) (hs : 0 < s)
    (hk : Continuous k) (hb : safe k) (hl : Continuous l) (hd : safe l) (t : ℝ) :
    avg ν g s (fun v => k v + l v) t = avg ν g s k t + avg ν g s l t := by
  simp only [avg,kernel,mul_add]
  exact integral_add (weighted_int hi hs hk hb _) (weighted_int hi hs hl hd _)

theorem avg_mul (ν : Measure Twins) (g : Twins → ℝ) (s : ℝ) (k : ℝ → ℝ) (c t : ℝ) :
    avg ν g s (fun v => c*k v) t = c*avg ν g s k t := by
  simp only [avg,kernel,mul_left_comm (g _) c,integral_const_mul]

theorem derivative (hw : IsBrownianReal coord W) (ht : 0 ≤ t) (hs : 0 < s)
    (hk : Family f k l) (hg : Measurable[pairedPast t] g) (hi : Integrable g (law p W)) :
    HasDerivWithinAt (avg (law p W) g s k) (avg (law p W) g s l t / s) (Ioi t) t := by
  induction hk with
  | atom hz hu => exact atom_derivative hw ht hs hz hu hg hi
  | @add f f' k l k' l' i j hi' hj' =>
    have he : avg (law p W) g s (fun v => k v+k' v) =
        fun u => avg (law p W) g s k u + avg (law p W) g s k' u :=
      funext (avg_add hi hs i.cont.1 i.safe.1 j.cont.1 j.safe.1)
    rw [he,avg_add hi hs i.cont.2 i.safe.2 j.cont.2 j.safe.2,add_div]
    exact hi'.add hj'
  | @mul c f k l _ ih =>
    rw [funext (avg_mul (law p W) g s k c),avg_mul,mul_div_assoc]
    exact ih.const_mul _

theorem evolution (hw : IsBrownianReal coord W) (ht : 0 ≤ t) (htu : t ≤ u) (hs : 0 < s)
    (hk : Family f k l) (hg : Measurable[pairedPast t] g) (hi : Integrable g (law p W)) :
    (∫ v in t..u, avg (law p W) g s l v / s) =
      avg (law p W) g s k u - avg (law p W) g s k t := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le htu
    (weighted_cont hi hs hk.cont.1 hk.safe.1).continuousOn _
    (((weighted_cont hi hs hk.cont.2 hk.safe.2).div_const s).intervalIntegrable _ _)
  exact fun _ hv => derivative hw (ht.trans hv.1.le) hs hk
    (hg.mono (monotone hv.1.le) le_rfl) hi

end CountingBounds.FreeHeat
end
