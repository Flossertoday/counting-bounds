module

public import CountingBounds.Gaussian.Tilt

@[expose] public section

/-!
# Finite linear combinations of Brownian coordinates
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

def finite (X : DriverPath → ℝ) :=
  ∃ I : Finset ℝ≥0, ∃ L : (I → ℝ) →L[ℝ] ℝ, ∀ ω, X ω = L (I.restrict (coord · ω))

theorem finite.atTime (s : ℝ≥0) : finite (coord s) :=
  ⟨{s},{ toFun x := x ⟨s,by simp⟩
         map_add' _ _ := rfl
         map_smul' _ _ := rfl },fun _ => rfl⟩

theorem finite.meas (hx : finite X) : Measurable X := by
  obtain ⟨I,L,hL⟩ := hx
  rw [funext hL]
  exact L.continuous.measurable.comp (.of_eval fun i => coord_meas i)

theorem finite.smul (hx : finite X) (a : ℝ) : finite (a • X) := by
  obtain ⟨I,L,hL⟩ := hx
  exact ⟨I,a • L,fun w => by rw [Pi.smul_apply,hL];rfl⟩

theorem finite.add (hx : finite X) (hy : finite Y) : finite (X+Y) := by
  obtain ⟨I,L,hL⟩ := hx
  obtain ⟨J,M,hM⟩ := hy
  let g (K : Finset ℝ≥0) (hK : K ⊆ I∪J) : (↥(I∪J) → ℝ) →L[ℝ] (K → ℝ) :=
    { toFun x i := x ⟨i.1,hK i.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact ⟨I∪J,L.comp (g I Finset.subset_union_left) + M.comp (g J Finset.subset_union_right),
    fun w => by rw [Pi.add_apply,hL,hM];rfl⟩

theorem finite.sub (hx : finite X) (hy : finite Y) : finite (X-Y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.smul (-1))

theorem finite.gaussian (hx : finite X) (hw : IsBrownianReal coord W) : HasGaussianLaw X W := by
  obtain ⟨I,L,hL⟩ := hx
  rw [funext hL]
  exact (hw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw I).map_fun L

theorem finite.square (hx : finite X) (hw : IsBrownianReal coord W) : MemLp X 2 W :=
  (hx.gaussian hw).memLp_two

end CountingBounds.Direction
end

/-!
# A common Brownian path model for known and unit Gaussian starts
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

open ProbabilityTheory.BrownianReal

def later (b : ℝ≥0) (ω : DriverPath) : DriverPath where
  w := fun u => coord (b+u) ω - coord b ω
  cont := (ω.cont.comp (continuous_const.add continuous_id)).sub continuous_const
  start := by simp

theorem later_meas (b : ℝ≥0) : Measurable (later b) := by
  rintro _ ⟨A,hA,rfl⟩
  exact (show Measurable (fun ω => (later b ω).w) from
    .of_eval fun u => (coord_meas _).sub (coord_meas _)) hA

omit [IsProbabilityMeasure W] in
theorem later_law (hw : IsBrownianReal coord W) (b : ℝ≥0) :
    W.map (later b) = W := by
  have hm : Measurable DriverPath.w := .of_eval fun _ => coord_meas _
  have hl : Measurable (fun ω => (later b ω).w) := hm.comp (later_meas b)
  have hX : IsProjectiveLimit (W.map (fun ω => (later b ω).w)) projectiveFamily := by
    intro I
    rw [Measure.map_map (by fun_prop) hl]
    exact ((hw.toIsPreBrownianReal.shift b).hasLaw I).map_eq
  have hY : IsProjectiveLimit (W.map DriverPath.w) projectiveFamily := by
    intro I
    rw [Measure.map_map (by fun_prop) hm]
    exact (hw.toIsPreBrownianReal.hasLaw I).map_eq
  ext A hA
  obtain ⟨B,hB,rfl⟩ := hA
  rw [Measure.map_apply (later_meas b) (hm hB),←Measure.map_apply hm hB,←hX.unique hY,
    Measure.map_apply hl hB]
  rfl

omit [IsProbabilityMeasure W] in
theorem later_indep (hw : IsBrownianReal coord W) (b : ℝ≥0) :
    IndepFun (coord b) (later b) W := by
  let j : Iic b := ⟨b,le_rfl⟩
  have h : IndepFun (coord b) (fun ω => (later b ω).w) W :=
    (hw.toIsPreBrownianReal.indepFun_shift b).symm.comp (measurable_pi_apply j) measurable_id
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  rintro A _ hA ⟨B,hB,rfl⟩
  exact h A B hA hB

abbrev Duo := DriverPath × DriverPath
abbrev double (W : Measure DriverPath) := W.prod W

def start (b : ℝ) (y : Plane) (ω : Duo) :=
  y + (scaleCoord (coord b.toNNReal ω.1),scaleCoord (coord b.toNNReal ω.2))

def originLaw (W : Measure DriverPath) (b : ℝ) (y : Plane) := (double W).map (start b y)

@[fun_prop] theorem start_meas (b : ℝ) (y : Plane) : Measurable (start b y) :=
  measurable_const.add ((measurable_const.mul ((coord_meas _).comp measurable_fst)).prodMk
    (measurable_const.mul ((coord_meas _).comp measurable_snd)))

instance (b : ℝ) (y : Plane) : IsProbabilityMeasure (originLaw W b y) :=
  (Measure.isProbabilityMeasure_map_iff (start_meas b y).aemeasurable).mpr inferInstance

theorem fixed_start (W : Measure DriverPath) [IsProbabilityMeasure W] (y : Plane) :
    originLaw W 0 y = Measure.dirac y := by
  have he : start 0 y = fun _ => y := by
    funext ω
    simp [start,coord,DriverPath.start,scaleCoord]
  simp [originLaw,he]

theorem unit_start (hw : IsBrownianReal coord W) :
    originLaw W 1 0 = heat 1 := by
  have he : start 1 0 = Prod.map (dx 0 (1:ℝ).toNNReal) (dx 0 (1:ℝ).toNNReal) := by
    funext ω
    simp [start,Prod.map,dx,coord,DriverPath.start]
  rw [originLaw,he,double,←Measure.map_prod_map _ _ (dx_meas _ _) (dx_meas _ _),
    dx_law hw _ one_pos,gaussian_product one_pos]

end CountingBounds.Direction
end

/-!
# An elementary axis and its covariance profile
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

structure Axis (W : Measure DriverPath) (t : ℝ) (X : DriverPath → ℝ) (h : ℝ → ℝ)
    (E : ℝ) : Prop where
  form : finite X
  zero_mean : (∫ ω, X ω ∂W) = 0
  profile : ∀ u : ℝ≥0, cov[X,coord u; W] = h u
  energy : cov[X,X; W] = E
  pos : 0 < E
  cont : Continuous h
  start : h 0 = 0
  stop : ∀ u, t ≤ u → h u = 1

def step (t d : ℝ) := coord (t+d).toNNReal - coord t.toNNReal
def ramp (t d u : ℝ) := min (t+d) u - min t u

theorem step_finite (t d : ℝ) : finite (step t d) :=
  (finite.atTime _).sub (finite.atTime _)

@[fun_prop] theorem ramp_cont (t d : ℝ) : Continuous (ramp t d) := by unfold ramp;fun_prop

theorem ramp_left (hd : 0 ≤ d) {u : ℝ} (h : u ≤ t) : ramp t d u = 0 := by
  rw [ramp,min_eq_right (by linarith : u ≤ t+d),min_eq_right h,sub_self]

theorem ramp_right (hd : 0 ≤ d) {u : ℝ} (h : t+d ≤ u) : ramp t d u = d := by
  rw [ramp,min_eq_left h,min_eq_left (by linarith : t ≤ u)]
  ring

theorem ramp_mid {u : ℝ} (h : u ∈ Icc t (t+d)) : ramp t d u = u-t := by
  rw [ramp,min_eq_right h.2,min_eq_left h.1]

omit [IsProbabilityMeasure W] in
theorem step_mean (hw : IsBrownianReal coord W) (t d : ℝ) :
    ∫ ω, step t d ω ∂W = 0 := by
  have hw' := hw.toIsPreBrownianReal
  rw [step,integral_sub' (hw'.integrable_eval _) (hw'.integrable_eval _),
    hw'.integral_eval,hw'.integral_eval,sub_self]

theorem step_cross (hw : IsBrownianReal coord W) (ht : 0 ≤ t) (hd : 0 ≤ d) (u : ℝ≥0) :
    cov[step t d,coord u; W] = ramp t d u := by
  have hf (i) := (finite.atTime i).square hw
  rw [step,covariance_sub_left (hf _) (hf _) (hf _),
    hw.toIsPreBrownianReal.covariance_eval,hw.toIsPreBrownianReal.covariance_eval,
    NNReal.coe_min,NNReal.coe_min,Real.coe_toNNReal _ ht,Real.coe_toNNReal _ (add_nonneg ht hd)]
  rfl

theorem step_energy (hw : IsBrownianReal coord W) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    cov[step t d,step t d; W] = d := by
  have hf (i) := (finite.atTime i).square hw
  change cov[step t d,coord (t+d).toNNReal-coord t.toNNReal; W] = d
  rw [covariance_sub_right ((step_finite t d).square hw) (hf _) (hf _),
    step_cross hw ht hd,step_cross hw ht hd,Real.coe_toNNReal _ ht,
    Real.coe_toNNReal _ (add_nonneg ht hd),ramp_left hd le_rfl,ramp_right hd le_rfl,sub_zero]

theorem initial (hw : IsBrownianReal coord W) (ht : 0 ≤ t) :
    Axis W (t+1) (step t 1) (ramp t 1) 1 :=
  ⟨step_finite _ _,step_mean hw _ _,step_cross hw ht zero_le_one,
    step_energy hw ht zero_le_one,one_pos,ramp_cont _ _,ramp_left zero_le_one ht,
    fun _ => ramp_right zero_le_one⟩

end CountingBounds.Direction
end

/-!
# Extending a direction by the next Brownian increment
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

def grow (t d : ℝ) (h : ℝ → ℝ) (u : ℝ) := (h u + ramp t d u) / (1+d)

@[fun_prop] theorem grow_cont (t d : ℝ) (hh : Continuous h) : Continuous (grow t d h) :=
  (hh.add (ramp_cont t d)).div_const _

theorem Axis.orth (hx : Axis W t X h E) (hw : IsBrownianReal coord W)
    (ht : 0 ≤ t) (hd : 0 ≤ d) : cov[X,step t d; W] = 0 := by
  have hf (i) := (finite.atTime i).square hw
  rw [step,covariance_sub_right (hx.form.square hw) (hf _) (hf _),hx.profile,hx.profile,
    Real.coe_toNNReal _ ht,Real.coe_toNNReal _ (add_nonneg ht hd),hx.stop t le_rfl,
    hx.stop (t+d) (by linarith),sub_self]

theorem Axis.extend (hx : Axis W t X h E) (hw : IsBrownianReal coord W)
    (ht : 0 ≤ t) (hd : 0 ≤ d) :
    Axis W (t+d) ((1+d)⁻¹ • (X+step t d)) (grow t d h) ((E+d)/(1+d)^2) := by
  have hf := hx.form.square hw
  have hg := (step_finite t d).square hw
  have hp : 0 < 1+d := by positivity
  refine ⟨(hx.form.add (step_finite t d)).smul _,?_,?_,?_,
    div_pos (add_pos_of_pos_of_nonneg hx.pos hd) (by positivity),grow_cont _ _ hx.cont,?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    rw [integral_const_mul,integral_add (hx.form.gaussian hw).integrable
      ((step_finite _ _).gaussian hw).integrable,hx.zero_mean,step_mean hw]
    ring
  · intro u
    rw [covariance_smul_left,covariance_add_left hf hg ((finite.atTime _).square hw),
      hx.profile,step_cross hw ht hd,grow,inv_mul_eq_div]
  · rw [covariance_smul_left,covariance_smul_right,covariance_add_left hf hg (hf.add hg),
      covariance_add_right hf hf hg,covariance_add_right hg hf hg,
      covariance_comm (step t d) X,hx.orth hw ht hd,hx.energy,step_energy hw ht hd]
    field_simp
    ring
  · rw [grow,hx.start,ramp_left hd ht,add_zero,zero_div]
  · intro u hu
    rw [grow,hx.stop u (by linarith),ramp_right hd hu,div_self hp.ne']

end CountingBounds.Direction
end

/-!
# Independence of the entire residual Brownian path and the selected direction
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

def Axis.remove (hx : Axis W t X h E) (ω : DriverPath) : DriverPath where
  w := fun u => coord u ω - (h u/E) * X ω
  cont := ω.cont.sub (((hx.cont.comp NNReal.continuous_coe).div_const _).mul continuous_const)
  start := by simp [coord,ω.start,hx.start]

omit [IsProbabilityMeasure W] in
theorem Axis.remove_meas (hx : Axis W t X h E) : Measurable hx.remove := by
  rintro _ ⟨B,hB,rfl⟩
  exact (show Measurable (fun ω => (hx.remove ω).w) from
    .of_eval fun u => (coord_meas _).sub (measurable_const.mul hx.form.meas)) hB

theorem Axis.independent (hx : Axis W t X h E) (hw : IsBrownianReal coord W) :
    IndepFun hx.remove X W := by
  let R := fun u ω => (hx.remove ω).w u
  let S := fun _ : Unit => X
  have hr (u) : finite (R u) := (finite.atTime u).sub (hx.form.smul (h u/E))
  have hi : IndepFun (fun ω u => R u ω) (fun ω j => S j ω) W := by
    apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    · apply hw.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess
      rintro (u | ⟨⟩)
      · exact hr u
      · exact hx.form
    · exact fun u => (hr u).meas.aemeasurable
    · exact fun _ => hx.form.meas.aemeasurable
    intro u _
    change cov[coord u - (h u/E) • X, X; W] = 0
    rw [covariance_sub_left ((finite.atTime u).square hw)
      ((hx.form.smul _).square hw) (hx.form.square hw),covariance_comm (coord u),
      hx.profile,covariance_smul_left,hx.energy,div_mul_cancel₀ _ hx.pos.ne',sub_self]
  have h' : IndepFun (fun ω => (hx.remove ω).w) X W :=
    hi.comp measurable_id (measurable_pi_apply ())
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h' ⊢
  rintro _ B ⟨A,hA,rfl⟩ hB
  exact h' A B hA hB

def project (s E : ℝ) (X : DriverPath → ℝ) (ω : DriverPath) :=
  scaleCoord (X ω / (E * √s))

omit [IsProbabilityMeasure W] in
theorem project_meas (hx : finite X) (s E : ℝ) : Measurable (project s E X) :=
  measurable_const.mul (hx.meas.div_const _)

omit [IsProbabilityMeasure W] in
theorem Axis.project_law (hx : Axis W t X h E) (hw : IsBrownianReal coord W) (hs : 0 < s) :
    W.map (project s E X) = gaussianReal 0 (((E*s)⁻¹)/2).toNNReal := by
  have he := hx.pos
  have hz : W.map (fun ω => X ω / (E*√s)) = gaussianReal 0 ((E*s)⁻¹).toNNReal := by
    change W.map ((fun v => v/(E*√s)) ∘ X) = _
    rw [←Measure.map_map (g := fun v => v/(E*√s)) (by fun_prop) hx.form.meas,
      (hx.form.gaussian hw).map_eq_gaussianReal,hx.zero_mean,
      ←covariance_self hx.form.meas.aemeasurable,hx.energy,gaussianReal_map_div_const,zero_div]
    congr 1
    ext
    rw [NNReal.coe_div,NNReal.coe_mk,Real.coe_toNNReal _ he.le,Real.coe_toNNReal _
      (by positivity),mul_pow,sq_sqrt hs.le]
    field_simp
  have hm : Measurable scaleCoord := measurable_const.mul measurable_id
  rw [←scaled (show 0 < (E*s)⁻¹ by positivity),←hz,Measure.map_map hm
    (hx.form.meas.div_const _)]
  rfl

end CountingBounds.Direction
end

/-!
# A one-step bound for the Gaussian precision after the survival tilt
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

def bill (b t : ℝ) (h : ℝ → ℝ) := ∫ u in (0:ℝ)..t, h (b+u)^2

def Cheap (W : Measure DriverPath) (b t K : ℝ) :=
  ∃ X h E, Axis W (b+t) X h E ∧ E + bill b t h ≤ K

theorem bill_cont (b : ℝ) (hh : Continuous h) :
    Continuous (fun u => h (b+u)^2) := by fun_prop

omit [IsProbabilityMeasure W] in
theorem bill_step (hx : Axis W (b+t) X h E) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    bill b (t+d) (grow (b+t) d h) ≤ bill b t h / (1+d)^2 + d := by
  have hc := bill_cont b (grow_cont (b+t) d hx.cont)
  have h₀ : (∫ u in (0:ℝ)..t, grow (b+t) d h (b+u)^2) = bill b t h / (1+d)^2 := by
    rw [bill,←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro u hu
    dsimp only
    rw [grow,ramp_left hd (add_le_add le_rfl hu.2),add_zero,div_pow]
  have h₁ : (∫ u in t..t+d, grow (b+t) d h (b+u)^2) ≤ ∫ _ in t..t+d, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd)
      (hc.intervalIntegrable _ _) intervalIntegrable_const
    intro u hu
    have h' : b+u ∈ Icc (b+t) (b+t+d) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    rw [grow,hx.stop (b+u) h'.1,ramp_mid h']
    exact pow_le_one₀ (div_nonneg (by linarith [hu.1]) (by positivity))
      ((div_le_one (by positivity : 0 < 1+d)).mpr (by linarith [hu.2]))
  rw [bill,←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (t+d)),h₀]
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
  linarith

omit [IsProbabilityMeasure W] in
theorem Cheap.mono {K K' : ℝ} (hx : Cheap W b t K) (hk : K ≤ K') : Cheap W b t K' := by
  obtain ⟨X,h,E,hi,hj⟩ := hx
  exact ⟨X,h,E,hi,hj.trans hk⟩

theorem Cheap.more {K : ℝ} (hx : Cheap W b t K) (hw : IsBrownianReal coord W)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    Cheap W b (t+d) ((K+d)/(1+d)^2+d) := by
  obtain ⟨X,h,E,hi,hj⟩ := hx
  rw [Cheap,←add_assoc b t d]
  refine ⟨_,_,_,hi.extend hw (add_nonneg hb ht) hd,?_⟩
  have hk := div_le_div_of_nonneg_right (add_le_add hj (le_refl d))
    (sq_nonneg (1+d))
  rw [add_div,add_div,add_div] at hk
  rw [add_div,add_div]
  linarith only [hk,bill_step hi ht hd]

end CountingBounds.Direction
end

/-!
# Iteration from a unit initial interval, including an unknown initial position
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

theorem origin (hw : IsBrownianReal coord W) : Cheap W 1 0 1 := by
  have hi : Axis W (1+0) (step 0 1) (ramp 0 1) 1 := by
    simpa using initial hw le_rfl
  exact ⟨_,_,_,hi,by simp [bill]⟩

theorem stable (hd : 0 ≤ d) (a : ℝ) :
    (1+d+a+d)/(1+d)^2+d ≤ 1+d+a*(1/(1+d)^2) := by
  have hp : 0 < 1+d := by positivity
  field_simp
  nlinarith [sq_nonneg d]

theorem Cheap.many {A : ℝ} (hx : Cheap W b t (1+d+A)) (hw : IsBrownianReal coord W)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hd : 0 ≤ d) (n : ℕ) :
    Cheap W b (t+n*d) (1+d+A*(1/(1+d)^2)^n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc t,pow_succ,←mul_assoc A]
    exact (ih.more hw hb (by positivity) hd).mono (stable hd _)

end CountingBounds.Direction
end

/-!
# The precision budget holds immediately for a unit Gaussian and after a uniform delay otherwise
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

theorem near (hw : IsBrownianReal coord W) (ht : 0 ≤ t) {K : ℝ} (hk : 1 < K) :
    Cheap W 1 t K := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t/(K-1))
  have hk' := sub_pos.mpr hk
  have hn' : 0 < (n:ℝ) := (div_nonneg ht hk'.le).trans_lt hn
  let d := t/n
  have hd : 0 ≤ d := by unfold d;positivity
  have hl : d < K-1 := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm];exact (div_lt_iff₀ hk').mp hn)
  have h := ((origin hw).mono (show 1 ≤ 1+d+0 by linarith)).many hw zero_le_one le_rfl hd n
  rw [zero_add,zero_mul,add_zero,show (n:ℝ)*d = t from mul_div_cancel₀ t hn'.ne'] at h
  exact h.mono (by linarith)

theorem precision (hs : 0 < s) (hu : s < 1) : 1 < 1/s :=
  (lt_div_iff₀ hs).mpr (by linarith)

end CountingBounds.Direction
end

/-!
# A finite Cameron–Martin direction with the exact linear-ramp charge
-/

noncomputable section
namespace CountingBounds.Rescale
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T s e b : ℝ} {r : Record} {n : ℕ}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open Direction
open scoped NNReal ProbabilityTheory

theorem axis (hw : IsBrownianReal coord W) (hu : 0 ≤ u) (ht : 0 < t) :
    Axis W (u+t) (t⁻¹ • step u t) (fun v => ramp u t v / t) (1/t) := by
  refine ⟨(step_finite _ _).smul _,?_,?_,?_,by positivity,(ramp_cont u t).div_const _,?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,step_mean hw,mul_zero]
  · intro v
    rw [covariance_smul_left,step_cross hw hu ht.le,inv_mul_eq_div]
  · rw [covariance_smul_left,covariance_smul_right,step_energy hw hu ht.le]
    field_simp
  · rw [ramp_left ht.le hu,zero_div]
  · intro v hv
    rw [ramp_right ht.le hv,div_self ht.ne']

theorem ramp_cost (ht : 0 < t) (hu : 0 ≤ u) :
    bill 0 (u+t) (fun v => ramp u t v / t) = t/3 := by
  have hc := bill_cont 0 ((ramp_cont u t).div_const t)
  have h0 : (∫ v in (0:ℝ)..u, (ramp u t (0+v)/t)^2) = ∫ _ in (0:ℝ)..u, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro v hv
    simp [ramp_left ht.le hv.2]
  have h1 : (∫ v in u..u+t, (ramp u t (0+v)/t)^2) =
      (∫ v in u..u+t, (v-u)^2) / t^2 := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : u ≤ u+t)]
    intro v hv
    dsimp only
    rw [zero_add,ramp_mid hv,div_pow]
  rw [Direction.bill,←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u (u+t)),h0,h1,
    intervalIntegral.integral_const,smul_eq_mul,mul_zero,zero_add,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^2) u,integral_pow]
  push_cast
  field_simp
  ring

theorem start (hw : IsBrownianReal coord W) (ht : 0 < t) (hu : t ≤ u) :
    Cheap W 0 u (1/t + t/3) := by
  have hh := sub_nonneg.mpr hu
  have h := axis hw hh ht
  rw [sub_add_cancel] at h
  rw [Cheap,zero_add]
  refine ⟨_,_,_,h,?_⟩
  rw [show bill 0 u (fun v => ramp (u-t) t v / t) = t/3 by
    simpa using ramp_cost ht hh]

end CountingBounds.Rescale
end

/-!
# The two independent laws before and after Gaussian projection
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

open Polar (pack pack_meas)
open ShiftTest (circ)

def run (b : ℝ) (y : Plane) (ω : Duo) : Space :=
  (start b y ω,Prod.map (later b.toNNReal) (later b.toNNReal) ω)

@[fun_prop] theorem run_meas (b : ℝ) (y : Plane) : Measurable (run b y) :=
  (start_meas _ _).prodMk ((later_meas _).prodMap (later_meas _))

theorem run_law (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) :
    MeasurePreserving (run b y) (double W) (source (originLaw W b y) W) := by
  let u := b.toNNReal
  have h := paired (coord_meas u) (later_meas u) (coord_meas u) (later_meas u)
    (later_indep hw u) (later_indep hw u)
  have hs : Measurable (fun p : Plane => y+(scaleCoord p.1,scaleCoord p.2)) :=
    measurable_const.add ((measurable_const.mul measurable_fst).prodMk
      (measurable_const.mul measurable_snd))
  have hi : IndepFun (start b y) (Prod.map (later u) (later u)) (double W) :=
    h.comp hs measurable_id
  refine ⟨run_meas _ _,?_⟩
  unfold run
  rw [hi.map_prod_eq_prod_map_map (start_meas _ _).aemeasurable
    ((later_meas _).prodMap (later_meas _)).aemeasurable,double,
    ←Measure.map_prod_map _ _ (later_meas _) (later_meas _),later_law hw]
  rfl

def along (s E : ℝ) (X : DriverPath → ℝ) : Duo → ℂ :=
  pack ∘ Prod.map (project s E X) (project s E X)

theorem along_meas (hx : finite X) (s E : ℝ) : Measurable (along s E X) :=
  pack_meas.comp ((project_meas hx _ _).prodMap (project_meas hx _ _))

def Axis.rest (hx : Axis W t X h E) := Prod.map hx.remove hx.remove

omit [IsProbabilityMeasure W] in
theorem Axis.rest_meas (hx : Axis W t X h E) : Measurable hx.rest :=
  hx.remove_meas.prodMap hx.remove_meas

theorem Axis.along_law (hx : Axis W t X h E) (hw : IsBrownianReal coord W) (hs : 0 < s) :
    (double W).map (along s E X) = circ (E*s)⁻¹ := by
  have hm := project_meas hx.form s E
  have he := hx.pos
  rw [along,←Measure.map_map pack_meas (hm.prodMap hm),double,←Measure.map_prod_map _ _ hm hm,
    hx.project_law hw hs,gaussian_product (show 0 < (E*s)⁻¹ by positivity)]

theorem Axis.split (hx : Axis W t X h E) (hw : IsBrownianReal coord W) (hs : 0 < s) :
    (double W).map (fun ω => (hx.rest ω,along s E X ω)) =
      ((double W).map hx.rest).prod (circ (E*s)⁻¹) := by
  have hr := hx.remove_meas
  have hp := project_meas hx.form s E
  have hi : IndepFun hx.remove (project s E X) W :=
    (hx.independent hw).comp measurable_id
      (show Measurable (fun v => scaleCoord (v / (E * √s))) by unfold scaleCoord;fun_prop)
  have h : IndepFun hx.rest (along s E X) (double W) :=
    (paired hr hp hr hp hi hi).comp measurable_id pack_meas
  rw [h.map_prod_eq_prod_map_map hx.rest_meas.aemeasurable
    (along_meas hx.form _ _).aemeasurable,hx.along_law hw hs]

end CountingBounds.Direction
end

/-!
# Reconstruction of the original signal from the independent residual and circular direction
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

def Axis.join (hx : Axis W t X h E) (s : ℝ) (ω : DriverPath) (v : ℝ) : DriverPath where
  w := fun i => coord i ω + √2 * (√s * h i) * v
  cont := by
    have hi := hx.cont.comp NNReal.continuous_coe
    exact ω.cont.add ((continuous_const.mul (continuous_const.mul hi)).mul continuous_const)
  start := by simp [coord,ω.start,hx.start]

omit [IsProbabilityMeasure W] in
theorem Axis.join_meas (hx : Axis W t X h E) (s : ℝ) :
    Measurable (Function.uncurry (hx.join s)) := by
  rintro _ ⟨A,hA,rfl⟩
  exact (show Measurable (fun p : DriverPath × ℝ => (hx.join s p.1 p.2).w) from
    .of_eval fun i => ((coord_meas i).comp measurable_fst).add
      (measurable_const.mul measurable_snd)) hA

omit [IsProbabilityMeasure W] in
theorem Axis.join_remove (hx : Axis W t X h E) (hs : 0 < s) (ω : DriverPath) :
    hx.join s (hx.remove ω) (project s E X ω) = ω := by
  have he := hx.pos
  suffices h' : (hx.join s (hx.remove ω) (project s E X ω)).w = ω.w by
    have heq : ∀ a b : DriverPath, a.w = b.w → a = b := by
      rintro ⟨a,_,_⟩ ⟨b,_,_⟩ (rfl : a = b)
      rfl
    exact heq _ _ h'
  funext i
  simp only [join,remove,project,scaleCoord,coord]
  field_simp
  ring

def Axis.merge (hx : Axis W t X h E) (s : ℝ) (p : Duo × ℂ) : Duo :=
  (hx.join s p.1.1 p.2.re,hx.join s p.1.2 p.2.im)

omit [IsProbabilityMeasure W] in
theorem Axis.merge_meas (hx : Axis W t X h E) (s : ℝ) : Measurable (hx.merge s) :=
  ((hx.join_meas s).comp (measurable_fst.fst.prodMk
    (Complex.measurable_re.comp measurable_snd))).prodMk
    ((hx.join_meas s).comp (measurable_fst.snd.prodMk
      (Complex.measurable_im.comp measurable_snd)))

theorem Axis.merge_law (hx : Axis W t X h E) (hw : IsBrownianReal coord W) (hs : 0 < s) :
    MeasurePreserving (hx.merge s) (((double W).map hx.rest).prod
      (ShiftTest.circ (E*s)⁻¹)) (double W) := by
  refine ⟨hx.merge_meas s,?_⟩
  rw [←hx.split hw hs,Measure.map_map (hx.merge_meas s)
    (hx.rest_meas.prodMk (along_meas hx.form _ _))]
  have he : hx.merge s ∘ (fun ω => (hx.rest ω,along s E X ω)) = id := by
    funext ω
    change (hx.join s (hx.remove ω.1) (project s E X ω.1),
      hx.join s (hx.remove ω.2) (project s E X ω.2)) = _
    rw [hx.join_remove hs,hx.join_remove hs]
    rfl
  rw [he,Measure.map_id]

end CountingBounds.Direction
end

/-!
# Affine dependence of the reconstructed path on the normalized endpoint
-/

noncomputable section
namespace CountingBounds.Direction
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open scoped NNReal ProbabilityTheory
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {X Y : DriverPath → ℝ}
  {b t s d E : ℝ} {h : ℝ → ℝ}

open Polar (pack)

def shape (b : ℝ) (h : ℝ → ℝ) (u : ℝ) := h (b.toNNReal + u.toNNReal : ℝ≥0)

theorem shape_cont (b : ℝ) (hh : Continuous h) : Continuous (shape b h) := by
  unfold shape;fun_prop

theorem shape_end (hb : 0 ≤ b) (ht : 0 ≤ t) :
    shape b h t = h (b+t) := by
  rw [shape,NNReal.coe_add,Real.coe_toNNReal _ hb,Real.coe_toNNReal _ ht]

theorem shape_budget (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 < s)
    (hk : E + bill b t h ≤ 1/s) :
    E*s + s*(∫ u in (0:ℝ)..t, shape b h u^2) ≤ 1 := by
  have he : (∫ u in (0:ℝ)..t, shape b h u^2) = bill b t h := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro u hu
    dsimp only
    rw [shape_end hb hu.1]
  rw [he]
  linarith [(le_div_iff₀ hs).mp hk]

theorem run_read (b : ℝ) (y : Plane) (ω : Duo) (u : ℝ) :
    signal u (run b y ω) = y + (scaleCoord (coord (b.toNNReal+u.toNNReal) ω.1),
      scaleCoord (coord (b.toNNReal+u.toNNReal) ω.2)) := by
  ext <;> simp [run,signal,start,later,coord,scaleCoord,Prod.map] <;> ring

omit [IsProbabilityMeasure W] in
theorem Axis.affine (hx : Axis W t X h E) (s b : ℝ) (y : Plane)
    (ω : Duo) (v : ℂ) (u : ℝ) :
    pack (signal u (run b y (hx.merge s (ω,v)))) = pack (signal u (run b y ω)) +
      ((√s * shape b h u : ℝ) : ℂ) * v := by
  rw [run_read,run_read]
  apply Complex.ext <;>
    simp [merge,join,coord,scaleCoord,shape] <;>
    field_simp <;> ring

def center (s : ℝ) (z : Plane) := pack z / ((√s : ℝ) : ℂ)

omit [IsProbabilityMeasure W] in
theorem Axis.at_end (hx : Axis W (b+t) X h E) (hs : 0 < s) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (y c : Plane) (ω : Duo) (v : ℂ) :
    center s (signal t (run b y (hx.merge s (ω,v))) - c) =
      v + center s (signal t (run b y ω) - c) := by
  rw [center,center,Polar.pack_sub,hx.affine,shape_end hb ht,hx.stop _ le_rfl,
    mul_one,Polar.pack_sub]
  have hn : ((√s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hs).ne'
  field_simp
  ring

end CountingBounds.Direction
end
