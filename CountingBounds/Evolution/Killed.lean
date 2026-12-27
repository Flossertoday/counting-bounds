module

public import CountingBounds.Evolution.Free

@[expose] public section

/-!
# Signed integral balances on a finite time interval
-/

noncomputable section
namespace CountingBounds.Balance
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {a b u : ℝ} {F G f g : ℝ → ℝ}

def Primitive (F f : ℝ → ℝ) (a b : ℝ) :=
  IntervalIntegrable f volume a b ∧
    ∀ u ∈ Icc a b, (∫ t in a..u, f t) = F u - F a

theorem abs_cont (hab : a ≤ b) (h : Primitive F f a b) : AbsolutelyContinuousOnInterval F a b := by
  have h₁ : AbsolutelyContinuousOnInterval (fun _ : ℝ => F a) a b :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) (by intros;simp)).absolutelyContinuousOnInterval
  apply (h₁.add (h.1.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
  rw [uIcc_of_le hab]
  intro u hu
  change F a + (∫ t in a..u, f t) = F u
  rw [h.2 _ hu]
  ring

theorem almost (hab : a ≤ b) (h : Primitive F f a b) :
    ∀ᵐ u ∂volume.restrict (Ioc a b), HasDerivAt F (f u) u := by
  rw [←restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae h.1.ae_hasDerivAt_integral] with u hu hd
  have hx : u ∈ uIcc a b := by rw [uIcc_of_le hab];exact Ioo_subset_Icc_self hu
  apply ((hd hx a left_mem_uIcc).const_add (F a)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
  rw [h.2 t (Ioo_subset_Icc_self ht)]
  ring

theorem fundamental (hab : a ≤ b) (h : AbsolutelyContinuousOnInterval F a b)
    (hd : ∀ᵐ u ∂volume.restrict (Ioc a b), HasDerivAt F (f u) u) :
    IntegrableOn f (Ioc a b) ∧ (∫ t in Ioc a b, f t) = F b - F a := by
  have he : deriv F =ᵐ[volume.restrict (Ioc a b)] f := hd.mono fun _ hh => hh.deriv
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h.intervalIntegrable_deriv
  refine ⟨hi.congr he,?_⟩
  rw [←integral_congr_ae he,←intervalIntegral.integral_of_le hab,h.integral_deriv_eq_sub]

theorem product (hab : a ≤ b) (hf : Primitive F f a b) (hg : Primitive G g a b) :
    (∫ t in Ioc a b, f t * G t + F t * g t) = F b * G b - F a * G a := by
  refine (fundamental hab ((abs_cont hab hf).fun_mul (abs_cont hab hg)) ?_).2
  filter_upwards [almost hab hf,almost hab hg] with u hu hv using hu.mul hv

end CountingBounds.Balance
end

/-!
# A normalized price when the terminal mass stays positive
-/

noncomputable section
namespace CountingBounds.Balance
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {a b u : ℝ} {F G f g : ℝ → ℝ}

theorem reciprocal {m : ℝ} (hm : 0 < m) :
    LipschitzOnWith ⟨1/m^2,by positivity⟩ (fun x : ℝ => x⁻¹) (Ici m) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h₁ := hm.trans_le hx
  have h₂ := hm.trans_le hy
  rw [Real.dist_eq,Real.dist_eq,show x⁻¹-y⁻¹ = (y-x)/(x*y) by field_simp,
    abs_div,abs_of_pos (mul_pos h₁ h₂),abs_sub_comm]
  change _ ≤ 1/m^2 * |x-y|
  rw [one_div,inv_mul_eq_div]
  have he : m^2 ≤ x*y := by rw [sq];exact mul_le_mul hx hy hm.le h₁.le
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) he

theorem quotient {m : ℝ} (hab : a ≤ b) (hm : 0 < m) (hG : ∀ u ∈ Icc a b, m ≤ G u)
    (hf : Primitive F f a b) (hg : Primitive G (fun v => -g v) a b) :
    let d := fun t => f t / (2*G t) + g t*F t/(2*(G t)^2)
    IntegrableOn d (Ioc a b) ∧ (∫ t in Ioc a b, d t) = F b/(2*G b) - F a/(2*G a) := by
  have hi : AbsolutelyContinuousOnInterval (fun t => (G t)⁻¹) a b :=
    (reciprocal hm).comp_absolutelyContinuousOnInterval
      (by rw [MapsTo,uIcc_of_le hab];exact hG) (abs_cont hab hg)
  have hc : AbsolutelyContinuousOnInterval (fun t => F t/(2*G t)) a b := by
    apply (((abs_cont hab hf).fun_mul hi).const_mul (1/2)).congr
    intro u _
    change 1/2*(F u * (G u)⁻¹) = _
    ring
  refine fundamental hab hc ?_
  filter_upwards [almost hab hf,almost hab hg,ae_restrict_mem measurableSet_Ioc] with u hu hv hw
  have hp := hm.trans_le (hG u (Ioc_subset_Icc_self hw))
  have hd := hu.fun_div (hv.const_mul 2) (by positivity)
  convert hd using 1
  field_simp
  ring

end CountingBounds.Balance
end

/-!
# Restriction, comparison and multiplication of absolutely continuous primitives
-/

noncomputable section
namespace CountingBounds.Balance
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {a b u : ℝ} {F G f g : ℝ → ℝ}

theorem Primitive.part {v : ℝ} (h : Primitive F f a b) (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) : Primitive F f u v := by
  have h₀ := hau.trans (huv.trans hvb)
  have hi {r s : ℝ} (hr : a ≤ r) (hrs : r ≤ s) (hs : s ≤ b) :
      IntervalIntegrable f volume r s := by
    apply h.1.mono_set
    rw [uIcc_of_le hrs,uIcc_of_le h₀]
    exact Icc_subset_Icc hr hs
  refine ⟨hi hau huv hvb,fun x hx => ?_⟩
  rw [←intervalIntegral.integral_interval_sub_left (hi le_rfl (hau.trans hx.1) (hx.2.trans hvb))
      (hi le_rfl hau (huv.trans hvb)),h.2 _ ⟨hau.trans hx.1,hx.2.trans hvb⟩,
      h.2 _ ⟨hau,huv.trans hvb⟩]
  ring

theorem Primitive.congr (h : Primitive F f a b) (hab : a ≤ b)
    (hFG : EqOn F G (Icc a b)) (hfg : EqOn f g (Icc a b)) : Primitive G g a b := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_,?_⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp h.1).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hfg (Ioc_subset_Icc_self ht))
  intro u hu
  rw [←hFG hu,←hFG (left_mem_Icc.mpr hab),←h.2 _ hu]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu.1]
  exact hfg.symm.mono (Icc_subset_Icc le_rfl hu.2)

theorem product_primitive (hab : a ≤ b) (hf : Primitive F f a b) (hg : Primitive G g a b) :
    Primitive (fun t => F t*G t) (fun t => f t*G t+F t*g t) a b := by
  refine ⟨(hf.1.mul_continuousOn (abs_cont hab hg).continuousOn).add
    (hg.1.continuousOn_mul (abs_cont hab hf).continuousOn),fun u hu => ?_⟩
  rw [intervalIntegral.integral_of_le hu.1]
  exact product hu.1 (hf.part le_rfl hu.1 hu.2) (hg.part le_rfl hu.1 hu.2)

theorem Primitive.end_value (hab : a ≤ b) (hf : Primitive F f a b) :
    (∫ t in Ioc a b, f t) = F b - F a := by
  rw [←intervalIntegral.integral_of_le hab,hf.2 b (right_mem_Icc.mpr hab)]

end CountingBounds.Balance
end

/-!
# Interchanging the time integral with a signed path expectation
-/

noncomputable section
namespace CountingBounds.Balance
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {a b u : ℝ} {F G f g : ℝ → Ω → ℝ}

abbrev window (a b : ℝ) := volume.restrict (Ioc a b)

theorem average (hab : a ≤ b) (h : ∀ x, Primitive (fun t => F t x) (fun t => f t x) a b)
    (hi : Integrable (Function.uncurry f) ((window a b).prod μ))
    (hF : ∀ u ∈ Icc a b, Integrable (F u) μ) :
    Primitive (fun t => ∫ x, F t x ∂μ) (fun t => ∫ x, f t x ∂μ) a b := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    hi.integral_prod_left,fun u hu => ?_⟩
  have hu' : Integrable (Function.uncurry f) ((window a u).prod μ) :=
    hi.mono_measure (Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right hu.2) le_rfl) le_rfl)
  rw [intervalIntegral.integral_of_le hu.1,integral_integral_swap hu',
    ←integral_sub (hF u hu) (hF a (left_mem_Icc.mpr hab))]
  apply integral_congr_ae
  exact ae_of_all _ fun x => ((h x).part le_rfl hu.1 hu.2).end_value hu.1

theorem decrease (hab : a ≤ b) (h : ∀ x, Primitive (fun t => F t x) (fun t => -g t x) a b)
    (hp : ∀ t x, 0 ≤ g t x) (hm : Measurable (Function.uncurry g))
    (ha : Integrable (F a) μ) (hb : Integrable (F b) μ) :
    Integrable (Function.uncurry g) ((window a b).prod μ) := by
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun x => ?_,(ha.sub hb).congr (ae_of_all _ fun x => ?_)⟩
  · have he := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (h x).1
    simpa only [IntegrableOn,Pi.neg_def,neg_neg,window,Function.uncurry] using he.neg
  have he := Primitive.end_value hab (h x)
  rw [integral_neg] at he
  simp only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (hp _ _),Pi.sub_apply,window]
  linarith

omit [SFinite μ] in
theorem mul_bounded (hi : Integrable (Function.uncurry f) ((window a b).prod μ))
    (hm : Measurable (Function.uncurry G)) {C : ℝ} (hc : ∀ u ∈ Icc a b, ∀ x, |G u x| ≤ C) :
    Integrable (Function.uncurry (fun t x => f t x*G t x)) ((window a b).prod μ) := by
  have hf : AEStronglyMeasurable (Function.uncurry (fun t x => f t x*G t x))
      ((window a b).prod μ) := hi.aestronglyMeasurable.mul hm.aestronglyMeasurable
  apply (hi.abs.mul_const C).mono' hf
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := window a b) (ν := μ)).ae
    (ae_restrict_mem measurableSet_Ioc)] with p hp
  simp only [Function.uncurry,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hc _ (Ioc_subset_Icc_self hp) _) (abs_nonneg _)

end CountingBounds.Balance
end

/-!
# Joint measurability of integrals with variable endpoints
-/

noncomputable section
namespace CountingBounds.Balance
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {a b u : ℝ} {F G f g : ℝ → Ω → ℝ}

theorem variableIntegral {A B : Ω → ℝ} {J : Ω → ℝ → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hJ : Measurable (Function.uncurry J)) :
    Measurable (fun x => ∫ t in Ioc (A x) (B x), J x t) := by
  let H := fun x => (Ioc (A x) (B x)).indicator (J x)
  have hm : Measurable (Function.uncurry H) := by
    have hs := (measurableSet_lt (hA.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hB.comp measurable_fst))
    exact hJ.indicator hs
  have he (x : Ω) : (∫ t, H x t) = ∫ t in Ioc (A x) (B x), J x t :=
    integral_indicator measurableSet_Ioc
  simp_rw [←he]
  exact (StronglyMeasurable.integral_prod_right hm.stronglyMeasurable).measurable

omit [SFinite μ] in
theorem bounded_int {F G : Ω → ℝ} (hF : Integrable F μ) (hG : Measurable G)
    {C : ℝ} (hc : ∀ x, |G x| ≤ C) : Integrable (fun x => F x * G x) μ := by
  have h : AEStronglyMeasurable (fun x => F x * G x) μ :=
    hF.aestronglyMeasurable.mul hG.aestronglyMeasurable
  apply (hF.abs.mul_const C).mono' h
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _)

theorem constant_band {F : Ω → ℝ} (hf : Integrable F μ) (a b : ℝ) :
    Integrable (fun p : ℝ × Ω => F p.2) ((window a b).prod μ) := by
  have : IsFiniteMeasure (window a b) := by unfold window;infer_instance
  exact hf.comp_snd _

end CountingBounds.Balance
end

/-!
# A nonnegative decreasing path density has an integrable loss over all paths and times
-/

noncomputable section
namespace CountingBounds.Balance
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {a b u : ℝ} {F G f g : ℝ → Ω → ℝ}

structure Falling (μ : Measure Ω) (F g : ℝ → Ω → ℝ) (a b : ℝ) : Prop where
  interval : a ≤ b
  Fm : Measurable (Function.uncurry F)
  gm : Measurable (Function.uncurry g)
  Fpos : ∀ u x, 0 ≤ F u x
  gpos : ∀ u x, 0 ≤ g u x
  Fi : ∀ u, Integrable (F u) μ
  gi : ∀ u, Integrable (g u) μ
  path : ∀ x, Primitive (fun u => F u x) (fun u => -g u x) a b

omit [SFinite μ] in
theorem Falling.le (h : Falling μ F g a b) (hu : u ∈ Icc a b) (x : Ω) : F u x ≤ F a x := by
  have he := ((h.path x).part le_rfl hu.1 hu.2).end_value hu.1
  rw [integral_neg] at he
  linarith [show 0 ≤ ∫ t in Ioc a u, g t x from integral_nonneg fun _ => h.gpos _ _]

theorem Falling.total (h : Falling μ F g a b) :
    Integrable (Function.uncurry g) ((window a b).prod μ) :=
  decrease h.interval h.path h.gpos h.gm (h.Fi _) (h.Fi _)

theorem Falling.band (h : Falling μ F g a b) :
    Integrable (Function.uncurry F) ((window a b).prod μ) := by
  apply (constant_band (h.Fi a) a b).mono' h.Fm.aestronglyMeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := window a b) (ν := μ)).ae
    (ae_restrict_mem measurableSet_Ioc)] with p hp
  rw [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (h.Fpos _ _)]
  exact h.le (Ioc_subset_Icc_self hp) _

theorem Falling.expect (h : Falling μ F g a b) :
    Primitive (fun t => ∫ x, F t x ∂μ) (fun t => -(∫ x, g t x ∂μ)) a b := by
  simp_rw [←integral_neg]
  exact average (f := fun t x => -g t x) h.interval h.path h.total.neg
    (fun t _ => h.Fi t)

omit [SFinite μ] in
theorem Falling.part {v : ℝ} (h : Falling μ F g a b) (ha : a ≤ u) (hu : u ≤ v) (hv : v ≤ b) :
    Falling μ F g u v :=
  ⟨hu,h.Fm,h.gm,h.Fpos,h.gpos,h.Fi,h.gi,fun x => (h.path x).part ha hu hv⟩

end CountingBounds.Balance
end

/-!
# A bounded terminal variable whose conditional mean is the current free kernel
-/

noncomputable section
namespace CountingBounds.Balance
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s a b t T : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

def flux (s : ℝ) (l : ℝ → ℝ) (t : ℝ) (x : Twins) := kernel s l t x / s

def future (s : ℝ) (k l : ℝ → ℝ) (T t : ℝ) (x : Twins) :=
  kernel s k T x - ∫ u in Ioc t T, flux s l u x

theorem kernel_joint (hk : Continuous k) (s : ℝ) :
    Measurable (Function.uncurry (kernel s k)) :=
  measurable_uncurry_of_continuous_of_measurable
    (FreeHeat.kernel_cont hk s) (FreeHeat.kernel_meas hk s)

theorem flux_joint (hl : Continuous l) (s : ℝ) :
    Measurable (Function.uncurry (flux s l)) := (kernel_joint hl s).div_const _

theorem flux_cont (hl : Continuous l) (s : ℝ) (x : Twins) :
    Continuous (fun t => flux s l t x) :=
  (FreeHeat.kernel_cont hl s x).div_const _

theorem flux_bound (hs : 0 < s) (hf : Family f k l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |flux s l t x| ≤ C := by
  obtain ⟨C,hC,h⟩ := FreeHeat.bound hs hf.safe.2
  refine ⟨C/s,by positivity,fun t x => ?_⟩
  rw [flux,abs_div,abs_of_pos hs]
  exact div_le_div_of_nonneg_right (h t x) hs.le

theorem tail_joint {Ω : Type*} [MeasurableSpace Ω] {L : ℝ → Ω → ℝ}
    (h : Measurable (Function.uncurry L)) (T : ℝ) :
    Measurable (fun p : ℝ × Ω => ∫ u in Ioc p.1 T, L u p.2) := by
  have hm : Measurable (Function.uncurry
      (fun p : ℝ × Ω => fun u => L u p.2)) :=
    h.comp (show Measurable (fun q : (ℝ × Ω) × ℝ => (q.2,q.1.2)) from
      measurable_snd.prodMk measurable_fst.snd)
  exact variableIntegral (A := Prod.fst) (B := fun _ => T) measurable_fst measurable_const hm

theorem future_joint (hf : Family f k l) (s T : ℝ) :
    Measurable (Function.uncurry (future s k l T)) := by
  exact ((FreeHeat.kernel_meas hf.cont.1 s T).comp measurable_snd).sub
    (tail_joint (flux_joint hf.cont.2 s) T)

theorem future_primitive (hf : Family f k l) (s : ℝ) (h : a ≤ T) (x : Twins) :
    Primitive (fun t => future s k l T t x) (fun t => flux s l t x) a T := by
  have hi := flux_cont hf.cont.2 s x
  refine ⟨hi.intervalIntegrable _ _,fun t ht => ?_⟩
  dsimp only
  rw [future,future,←intervalIntegral.integral_of_le ht.2,←intervalIntegral.integral_of_le h,
    ←intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable a t) (hi.intervalIntegrable t T)]
  ring

theorem future_bound (hs : 0 < s) (hf : Family f k l) (_h : a ≤ T) :
    ∃ C : ℝ, ∀ t ∈ Icc a T, ∀ x, |future s k l T t x| ≤ C := by
  obtain ⟨D,_,hD⟩ := FreeHeat.bound hs hf.safe.1
  obtain ⟨A,hA,ha⟩ := flux_bound hs hf
  refine ⟨D+(T-a)*A,fun t ht x => ?_⟩
  refine (abs_sub _ _).trans (add_le_add (hD _ _) ?_)
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (flux_cont hf.cont.2 s x).intervalIntegrable (μ := volume) t T
  rw [←intervalIntegral.integral_of_le ht.2]
  refine (intervalIntegral.integral_mono_on ht.2 hi.norm
    (intervalIntegrable_const (c := A)) (fun u _ => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact ha _ _
  · rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) hA

end CountingBounds.Balance
end

/-!
# Free heat identity with the integral on the same path as the terminal evaluation
-/

noncomputable section
namespace CountingBounds.Balance
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s a b t T : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

theorem read_time {Ω : Type*} [MeasurableSpace Ω] {F : ℝ → Ω → ℝ}
    (hf : Measurable (Function.uncurry F)) (t : ℝ) : Measurable (F t) :=
  hf.comp measurable_prodMk_left

theorem future_meas (hf : Family f k l) (s T t : ℝ) :
    Measurable (future s k l T t) :=
  read_time (future_joint hf s T) t

theorem future_mean (hw : IsBrownianReal coord W) (hs : 0 < s) (ht : 0 ≤ t) (htu : t ≤ T)
    (hf : Family f k l) (hg : Measurable[FreeHeat.pairedPast t] g)
    (hi : Integrable g (FreeHeat.law p W)) :
    (∫ x, g x * future s k l T t x ∂FreeHeat.law p W) =
      ∫ x, g x * kernel s k t x ∂FreeHeat.law p W := by
  obtain ⟨C,_,hC⟩ := flux_bound hs hf
  have h : Integrable (Function.uncurry fun u x => g x * flux s l u x)
      ((window t T).prod (FreeHeat.law p W)) :=
    mul_bounded (f := fun _ => g) (constant_band hi t T) (flux_joint hf.cont.2 _)
      (C := C) (fun u _ => hC u)
  have he := FreeHeat.evolution hw ht htu hs hf hg hi
  rw [intervalIntegral.integral_of_le htu] at he
  have hi' : Integrable (fun x => ∫ u in Ioc t T, g x * flux s l u x ∂volume)
      (FreeHeat.law p W) := h.integral_prod_right
  simp only [future,mul_sub,←integral_const_mul]
  rw [integral_sub (FreeHeat.weighted_int hi hs hf.cont.1 hf.safe.1 T) hi',
    ←integral_integral_swap h]
  simp only [flux,←mul_div_assoc,integral_div,window]
  unfold FreeHeat.avg at he
  rw [integral_div] at he
  rw [he,sub_sub_cancel]

end CountingBounds.Balance
end

/-!
# The generator identity with path-dependent survival and fixed past clicks
-/

noncomputable section
namespace CountingBounds.Balance
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Records
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
    [IsProbabilityMeasure p] {s a b t T : ℝ} {g : Twins → ℝ}
    {f : ℕ → ℝ} {k l : ℝ → ℝ}

variable {F G : ℝ → Twins → ℝ}

theorem with_future (hs : 0 < s) (hf : Family f k l)
    (h : Falling (FreeHeat.law p W) F G a T) :
    Primitive (fun t => ∫ x, F t x * future s k l T t x ∂FreeHeat.law p W)
      (fun t => ∫ x, -G t x * future s k l T t x + F t x * flux s l t x ∂FreeHeat.law p W)
      a T := by
  obtain ⟨C,hC⟩ := future_bound hs hf h.interval
  obtain ⟨D,_,hD⟩ := flux_bound hs hf
  refine average (F := fun t x => F t x * future s k l T t x)
    (f := fun t x => -G t x * future s k l T t x + F t x * flux s l t x)
    h.interval (fun x => product_primitive h.interval (h.path x)
      (future_primitive hf s h.interval x)) ?_ (fun t ht => ?_)
  · exact (mul_bounded (f := fun t x => -G t x) h.total.neg
      (future_joint hf s T) hC).add (mul_bounded h.band (flux_joint hf.cont.2 s)
        (C := D) (fun t _ => hD t))
  · exact bounded_int (h.Fi t) (future_meas hf s T t) (hC t ht)

theorem killed (hw : IsBrownianReal coord W) (hs : 0 < s) (ha : 0 ≤ a)
    (hf : Family f k l) (h : Falling (FreeHeat.law p W) F G a T)
    (hF : ∀ t ∈ Icc a T, Measurable[FreeHeat.pairedPast t] (F t))
    (hG : ∀ t ∈ Icc a T, Measurable[FreeHeat.pairedPast t] (G t)) :
    Primitive (fun t => ∫ x, F t x * kernel s k t x ∂FreeHeat.law p W)
      (fun t => (∫ x, F t x * kernel s l t x ∂FreeHeat.law p W) / s -
        ∫ x, G t x * kernel s k t x ∂FreeHeat.law p W) a T := by
  apply (with_future hs hf h).congr h.interval
  · exact fun _ ht => future_mean hw hs (ha.trans ht.1) ht.2 hf (hF _ ht) (h.Fi _)
  intro t ht
  have he := future_mean hw hs (ha.trans ht.1) ht.2 hf (hG _ ht) (h.gi _)
  obtain ⟨C,hC⟩ := future_bound hs hf h.interval
  have hi := bounded_int (h.gi t) (future_meas hf s T t) (hC t ht)
  have hj : Integrable (fun x => F t x * flux s l t x) (FreeHeat.law p W) := by
    simp only [flux,←mul_div_assoc]
    exact (FreeHeat.weighted_int (h.Fi t) hs hf.cont.2 hf.safe.2 t).div_const _
  dsimp only
  simp only [neg_mul]
  have hi' : Integrable (fun x => -(G t x * future s k l T t x)) (FreeHeat.law p W) := hi.neg
  rw [integral_add hi' hj,integral_neg,he]
  simp only [flux,←mul_div_assoc,integral_div]
  ring

end CountingBounds.Balance
end
