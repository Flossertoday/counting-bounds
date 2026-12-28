module

public import CountingBounds.Gaussian.Direction

@[expose] public section

/-!
# Unnormalized record densities and intensities along the original signal
-/

noncomputable section
namespace CountingBounds.Records
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Direction
open Polar (pack pack_meas pack_q)
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
  {a : ℝ → Plane} {b s t T : ℝ} {y : Plane} {r : Record}

def Limited (a : ℝ → Plane) := Measurable a ∧ ∃ n : ℕ, ∀ u, q (a u) ≤ n

theorem Limited.useful (h : Limited a) (t : ℝ) : Polar.useful t a := by
  obtain ⟨hm,n,hn⟩ := h
  exact Link.good hm hn t

def rate (a : ℝ → Plane) (t : ℝ) (ω : Space) := q (signal t ω - a t)
def fixed (a : ℝ → Plane) (r : Record) (ω : Space) := ∏ i, rate a (r.2 i) ω
def weight (a : ℝ → Plane) (r : Record) (t : ℝ) (ω : Space) :=
  exp (-Polar.cost t a ω) * fixed a r ω

theorem rate_pos (a : ℝ → Plane) (t : ℝ) (ω : Space) : 0 ≤ rate a t ω := q_nonneg _

theorem fixed_pos (a : ℝ → Plane) (r : Record) (ω : Space) : 0 ≤ fixed a r ω :=
  Finset.prod_nonneg fun _ _ => rate_pos _ _ _

theorem weight_pos (a : ℝ → Plane) (r : Record) (t : ℝ) (ω : Space) :
    0 ≤ weight a r t ω := mul_nonneg (exp_pos _).le (fixed_pos _ _ _)

theorem weight_le (a : ℝ → Plane) (r : Record) (t : ℝ) (ω : Space) :
    weight a r t ω ≤ fixed a r ω := by
  have h : 0 ≤ Polar.cost t a ω := integral_nonneg fun _ => q_nonneg _
  exact mul_le_of_le_one_left (fixed_pos _ _ _) (exp_le_one_iff.mpr (neg_nonpos.mpr h))

theorem score_real (a : ℝ → Plane) (r : Record) (t : ℝ) (ω : Space) :
    Polar.score t r a ω = ENNReal.ofReal (weight a r t ω) := by
  rw [weight,ENNReal.ofReal_mul (exp_pos _).le,fixed,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => rate_pos _ _ _]
  rfl

theorem rate_meas (a : ℝ → Plane) (t : ℝ) : Measurable (rate a t) :=
  measurable_q.comp ((Cluster.read_signal _).sub measurable_const)

theorem fixed_meas (a : ℝ → Plane) (r : Record) : Measurable (fixed a r) :=
  Finset.measurable_prod _ fun _ _ => rate_meas _ _

theorem weight_meas (ha : Measurable a) (r : Record) (t : ℝ) :
    Measurable (weight a r t) := by
  have he (ω : Space) : (Polar.score t r a ω).toReal = weight a r t ω := by
    rw [score_real,ENNReal.toReal_ofReal (weight_pos _ _ _ _)]
  rw [←funext he]
  exact (Polar.score_meas t r ha).ennreal_toReal

theorem rate_int (ha : Limited a) (ht : 0 ≤ t) (ω : Space) :
    IntervalIntegrable (fun u => rate a u ω) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  apply Integrable.mono' (((Cluster.q_int 0 t ω).const_mul 2).add
    ((ha.useful t).2.const_mul 2)) (measurable_q.comp
    ((Drivers.paths ω).measurable.sub ha.1)).aestronglyMeasurable
  refine ae_of_all _ fun u => ?_
  change ‖q (signal u ω-a u)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (q_nonneg _)]
  exact distance_bound _ _

end CountingBounds.Records
end

/-!
# The fixed-record test after conditioning on the orthogonal path
-/

noncomputable section
namespace CountingBounds.Records
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Direction
open Polar (pack pack_meas pack_q)
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
  {a : ℝ → Plane} {b s t T : ℝ} {y : Plane} {r : Record}

variable {X : DriverPath → ℝ} {h : ℝ → ℝ} {E : ℝ} {φ : ℂ → ℝ}

def endpoint (s : ℝ) (c : Plane) (t : ℝ) (ω : Space) :=
  center s (signal t ω - c)

theorem endpoint_meas (s : ℝ) (c : Plane) (t : ℝ) : Measurable (endpoint s c t) :=
  (pack_meas.comp ((Cluster.read_signal _).sub measurable_const)).div_const _

def offset (a : ℝ → Plane) (c : Plane) (s b t : ℝ) (y : Plane) (h : ℝ → ℝ)
    (ω : Duo) (u : ℝ) :=
  pack (signal u (run b y ω) - a u) -
    ((√s * shape b h u : ℝ) : ℂ) * endpoint s c t (run b y ω)

omit [IsProbabilityMeasure W] in
theorem split_rate (hx : Axis W (b+t) X h E) (a : ℝ → Plane) (c : Plane)
    (s : ℝ) (y : Plane) (ω : Duo) (v : ℂ) (u : ℝ) :
    rate a u (run b y (hx.merge s (ω,v))) =
    size (ShiftTest.path (offset a c s b t y h ω) (shape b h) s
      (v+endpoint s c t (run b y ω)) u) := by
  rw [rate,←pack_q,Polar.pack_sub,hx.affine,size,ShiftTest.path,offset,Polar.pack_sub]
  congr 2
  ring

omit [IsProbabilityMeasure W] in
theorem conditional (hx : Axis W (b+t) X h E) (hs : 0 < s) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hk : E + Direction.bill b t h ≤ 1/s) (ha : Limited a) (y c : Plane) (r : Record)
    (hφ : small φ) (hp : ShiftTest.Positive φ) (ω : Duo) :
    0 ≤ ∫ v, weight a r t (run b y (hx.merge s (ω,v))) *
      φ (endpoint s c t (run b y (hx.merge s (ω,v)))) ∂ShiftTest.circ (E*s)⁻¹ := by
  let G := offset a c s b t y h ω
  let z := endpoint s c t (run b y ω)
  have hc (w : ℂ) : IntervalIntegrable (fun u => size (ShiftTest.path G (shape b h) s w u))
      volume 0 t := by
    have hi := rate_int ha ht (run b y (hx.merge s (ω,w-z)))
    simp only [split_rate hx a c,show endpoint s c t (run b y ω) = z from rfl,
      sub_add_cancel] at hi
    exact hi
  have hm (v : ℂ) : Polar.cost t a (run b y (hx.merge s (ω,v))) =
      ShiftTest.cost G (shape b h) s t (v+z) := by
    rw [ShiftTest.cost,intervalIntegral.integral_of_le ht]
    exact integral_congr_ae (ae_of_all _ fun u => split_rate hx a c _ _ _ _ u)
  have he (v : ℂ) : endpoint s c t (run b y (hx.merge s (ω,v))) = v+z :=
    hx.at_end hs hb ht _ _ _ _
  simp only [weight,fixed,he,hm,split_rate hx a c]
  exact ShiftTest.section_positive hs ht (mul_pos hx.pos hs) (shape_cont _ hx.cont)
    (shape_budget hb ht hs hk) hc z r hφ hp

end CountingBounds.Records
end

/-!
# Polynomial moment bounds for every fixed finite record and both starting laws
-/

noncomputable section
namespace CountingBounds.Records
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Direction
open Polar (pack pack_meas pack_q)
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
  {a : ℝ → Plane} {b s t T : ℝ} {y : Plane} {r : Record}

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

def Moments (μ : Measure Ω) (f : Ω → ℝ) := ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ

theorem Moments.mul (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun x => f x*g x) := by
  intro p hp
  have : ENNReal.HolderTriple (2*p) (2*p) p := by
    constructor
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by finiteness)),
      ←add_mul,ENNReal.inv_two_add_inv_two,one_mul]
  have h : 2*p ≠ ∞ := by finiteness
  exact (hf _ h).fun_mul (hg _ h)

theorem Moments.sq (hf : Moments μ f) : Moments μ (fun x => f x^2) := by
  simpa only [_root_.sq] using hf.mul hf

theorem Moments.add (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun x => f x+g x) := fun p h => (hf p h).add (hg p h)

theorem Moments.prod [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) (F : ι → Ω → ℝ)
    (h : ∀ i, Moments μ (F i)) :
    Moments μ (fun x => ∏ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty];exact fun _ _ => memLp_const _
  | @insert i s hi ih => simp only [Finset.prod_insert hi];exact (h i).mul ih

theorem Moments.int [IsFiniteMeasure μ] (hf : Moments μ f) : Integrable f μ :=
  (hf 1 (by finiteness)).integrable le_rfl

end

abbrev model (W : Measure DriverPath) (b : ℝ) (y : Plane) := source (originLaw W b y) W

theorem rate_mom (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) (a : ℝ → Plane) (t : ℝ) :
    Moments (model W b y) (rate a t) := by
  have hr := run_law hw b y
  have he : Moments (double W) (rate a t ∘ run b y) := by
    let u := b.toNNReal+t.toNNReal
    have hf : Moments W (coord u) := fun _ hp =>
      (hw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval u).memLp hp
    have h₁ : Moments (double W) (fun ω => y.1+scaleCoord (coord u ω.1)-(a t).1) :=
      fun p hp => ((memLp_const _).add (((hf p hp).comp_fst W).const_mul _)).sub (memLp_const _)
    have h₂ : Moments (double W) (fun ω => y.2+scaleCoord (coord u ω.2)-(a t).2) :=
      fun p hp => ((memLp_const _).add (((hf p hp).comp_snd W).const_mul _)).sub (memLp_const _)
    simp only [Function.comp_def,rate,run_read]
    exact h₁.sq.add h₂.sq
  intro p hp
  rw [model,←hr.map_eq,memLp_map_measure_iff (rate_meas a t).aestronglyMeasurable
    hr.measurable.aemeasurable]
  exact he p hp

theorem fixed_mom (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) (a : ℝ → Plane)
    (r : Record) : Moments (model W b y) (fixed a r) :=
  Moments.prod _ (fun i => rate a (r.2 i)) (fun _ => rate_mom hw b y a _)

theorem weight_mom (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) (ha : Measurable a)
    (r : Record) (t : ℝ) : Moments (model W b y) (weight a r t) := by
  intro p hp
  apply (fixed_mom hw b y a r p hp).mono' (weight_meas ha r t).aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_pos _ _ _ _)]
    exact weight_le _ _ _ _

end CountingBounds.Records
end

/-!
# The original Brownian likelihood passes every one-coordinate polynomial test
-/

noncomputable section
namespace CountingBounds.Records
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Direction
open Polar (pack pack_meas pack_q)
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
  {a : ℝ → Plane} {b s t T : ℝ} {y : Plane} {r : Record}

theorem center_sq (hs : 0 < s) (z : Plane) : size (center s z) = q z / s := by
  rw [Direction.center,size,norm_div,div_pow,pack_q,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),sq_sqrt hs.le]

theorem sample (hw : IsBrownianReal coord W) (b : ℝ) (hs : 0 < s)
    (ha : Measurable a) (y c : Plane) (r : Record) (t : ℝ) :
    Sample (model W b y) (weight a r t) (endpoint s c t) := by
  refine ⟨weight_meas ha _ _,endpoint_meas _ _ _,weight_pos _ _ _,?_⟩
  have hh : Moments (model W b y) (fun ω => cap (endpoint s c t ω)) := by
    simp only [cap,endpoint,center_sq hs,div_eq_mul_inv]
    intro p hp
    exact (memLp_const _).add ((rate_mom hw b y (fun _ => c) t p hp).mul_const _)
  exact ((weight_mom hw b y ha r t).mul hh).int

theorem test (hw : IsBrownianReal coord W) (hs : 0 < s) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hk : Cheap W b t (1/s)) (ha : Limited a) (y c : Plane) (r : Record) :
    Tests (model W b y) (weight a r t) (endpoint s c t) := by
  have hm := sample hw b hs ha.1 y c r t
  refine ⟨hm,fun φ hφ hp => ?_⟩
  obtain ⟨X,h,E,hx,hk⟩ := hk
  have : IsProbabilityMeasure ((double W).map hx.rest) :=
    (Measure.isProbabilityMeasure_map_iff hx.rest_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ShiftTest.circ (E*s)⁻¹) := by
    rw [←hx.along_law hw hs]
    exact (Measure.isProbabilityMeasure_map_iff (along_meas hx.form _ _).aemeasurable).mpr
      inferInstance
  have hr := (run_law hw b y).comp (hx.merge_law hw hs)
  have hi := hr.integrable_comp_of_integrable (hm.test_int hφ)
  have hf : Measurable (fun ω => weight a r t ω * φ (endpoint s c t ω)) :=
    hm.weight.mul (hφ.1.comp hm.coord)
  rw [model,←hr.map_eq,integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable]
  refine le_trans ?_ (integral_prod _ hi).symm.le
  exact integral_nonneg fun ω => conditional hx hs hb ht hk ha y c r hφ hp ω

end CountingBounds.Records
end

/-!
# Updating a weight at a count
-/

noncomputable section
namespace CountingBounds.Records
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open PairTest Direction
open Polar (pack pack_meas pack_q)
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {p : Measure Plane}
  {a : ℝ → Plane} {b s t T : ℝ} {y : Plane} {r : Record}
variable {μ : Measure Space} {w : Space → ℝ} {f : ℕ → ℝ} {k l : ℝ → ℝ} {e : ℝ}

def update (a : ℝ → Plane) (t : ℝ) (w : Space → ℝ) (ω : Space) := w ω * rate a t ω

theorem energy_eq (hs : 0 < s) (μ : Measure Space) (a : ℝ → Plane)
    (t : ℝ) (w : Space → ℝ) :
    energy μ w (endpoint s (a t) t) = amount μ (update a t w) / s := by
  simp only [energy,endpoint,center_sq hs,amount,update,rate,←mul_div_assoc,integral_div]

end CountingBounds.Records
end
