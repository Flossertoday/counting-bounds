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
# Physical units, unnormalized pair charges and the common-click update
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

abbrev Twins := Space × Space

def separate (t : ℝ) (x : Twins) := signal t x.1 - signal t x.2
def spread (s t : ℝ) (x : Twins) := q (separate t x) / (2*s)
def kernel (s : ℝ) (k : ℝ → ℝ) (t : ℝ) (x : Twins) := k (spread s t x)
def twice (w : Space → ℝ) (x : Twins) := w x.1 * w x.2
def both (a : ℝ → Plane) (t : ℝ) (x : Twins) := rate a t x.1 + rate a t x.2
def update (a : ℝ → Plane) (t : ℝ) (w : Space → ℝ) (ω : Space) := w ω * rate a t ω

def charge (μ : Measure Space) (s : ℝ) (k : ℝ → ℝ) (t : ℝ) (w : Space → ℝ) :=
  ∫ x, twice w x * kernel s k t x ∂μ.prod μ

def spending (μ : Measure Space) (s : ℝ) (k : ℝ → ℝ) (a : ℝ → Plane) (t : ℝ)
    (w : Space → ℝ) :=
  ∫ x, twice w x * both a t x * kernel s k t x ∂μ.prod μ

def potential (μ : Measure Space) (s : ℝ) (k : ℝ → ℝ) (t : ℝ) (w : Space → ℝ) :=
  charge μ s k t w / (2*amount μ w)

def drift (μ : Measure Space) (s : ℝ) (k l : ℝ → ℝ) (a : ℝ → Plane) (t : ℝ)
    (w : Space → ℝ) := charge μ s l t w / s - spending μ s k a t w

theorem energy_eq (hs : 0 < s) (μ : Measure Space) (a : ℝ → Plane)
    (t : ℝ) (w : Space → ℝ) :
    energy μ w (endpoint s (a t) t) = amount μ (update a t w) / s := by
  simp only [energy,endpoint,center_sq hs,amount,update,rate,←mul_div_assoc,integral_div]

theorem difference (hs : 0 < s) (c : Plane) (t : ℝ) (x : Twins) :
    size (mix (endpoint s c t x.1,endpoint s c t x.2)).2 = spread s t x := by
  have he : endpoint s c t x.1 - endpoint s c t x.2 = Direction.center s (separate t x) := by
    simp only [endpoint,Direction.center,separate,Polar.pack_sub,←sub_div,sub_sub_sub_cancel_right]
  rw [mix_eq]
  dsimp only
  rw [size_mul,root_size,he,center_sq hs,spread]
  ring

theorem charge_eq (hs : 0 < s) (μ : Measure Space) (k : ℝ → ℝ) (c : Plane)
    (t : ℝ) (w : Space → ℝ) :
    amount2 μ w (endpoint s c t) (val k) = charge μ s k t w := by
  unfold amount2 charge
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [joint,val,price,difference hs,twice,kernel])

theorem spent_eq (hs : 0 < s) (μ : Measure Space) (k : ℝ → ℝ) (a : ℝ → Plane)
    (t : ℝ) (w : Space → ℝ) :
    amount2 μ w (endpoint s (a t) t) (loss k) = spending μ s k a t w / s := by
  rw [spending,←integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [joint,PairTest.loss,val,price,difference hs,PairTest.total,twice,kernel,both,rate]
  simp only [endpoint,center_sq hs]
  ring

theorem clicked_eq (hs : 0 < s) (μ : Measure Space) (k : ℝ → ℝ) (a : ℝ → Plane)
    (t : ℝ) (w : Space → ℝ) :
    amount2 μ w (endpoint s (a t) t) (payoff k) =
      charge μ s k t (update a t w) / s^2 := by
  rw [charge,←integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [joint,payoff,val,price,difference hs,twice,kernel,update,rate]
  simp only [endpoint,center_sq hs]
  ring

end CountingBounds.Records
end

/-!
# Exact scalar normalization of the two-copy certificate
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

theorem physical {M L s : ℝ} (hm : 0 < M) (hL : 0 < L) (hs : 0 < s)
    (e U D B J : ℝ) (h : 0 ≤ target e (1/s^2) (L/s/M) (M^2) (2*(L/s)*M)
      U D (B/s) (J/s^2)) :
    4*s/3*M ≤ (1+defect e (1/s^2))*L + ((D/s-B)/(2*M)+L*U/(2*M^2)) + J/(2*L) := by
  have he : target e (1/s^2) (L/s/M) (M^2) (2*(L/s)*M) U D (B/s) (J/s^2) *
      (s^2/(2*L)) =
      (1+defect e (1/s^2))*L + ((D/s-B)/(2*M)+L*U/(2*M^2)) + J/(2*L) - 4*s/3*M := by
    unfold target
    field_simp
    ring
  exact sub_nonneg.mp ((mul_nonneg h (by positivity : 0 ≤ s^2/(2*L))).trans_eq he)

end CountingBounds.Records
end

/-!
# A local inequality with only the original record law and the scalar precision budget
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

def derivativeFee (μ : Measure Space) (s : ℝ) (k l : ℝ → ℝ) (a : ℝ → Plane) (t : ℝ)
    (w : Space → ℝ) := drift μ s k l a t w / (2*amount μ w) +
      amount μ (update a t w) * charge μ s k t w / (2*(amount μ w)^2)

theorem positive_cost [SFinite μ] (hs : 0 < s) (a : ℝ → Plane)
    (ht : Tests μ w (endpoint s (a t) t)) (hm : 0 < amount μ w) :
    amount μ w ≤ amount μ (update a t w) / s := by
  rw [←energy_eq hs]
  exact ht.energy_le hm

theorem price_bounds [SFinite μ] (hs : 0 < s) (c : Plane)
    (ht : Tests μ w (endpoint s c t)) (hf : Family f k l) (hc : close e f) :
    0 ≤ potential μ s k t w ∧ potential μ s k t w ≤
      (1551/1000+e)/2 * amount μ w := by
  have h := ht.price_range hf hc
  rw [charge_eq hs] at h
  have hm : 0 ≤ amount μ w := integral_nonneg ht.1.pos
  refine ⟨div_nonneg h.1 (by positivity),?_⟩
  rcases hm.eq_or_lt with he|hp
  · simp [potential,←he]
  rw [potential,div_le_iff₀ (by positivity)]
  exact h.2.trans_eq (by ring)

theorem comparison [SFinite μ] (hs : 0 < s) (hu : s ≤ 1) (a : ℝ → Plane)
    (ht : Tests μ w (endpoint s (a t) t)) (hm : 0 < amount μ w)
    (hf : Family f k l) (hc : close e f) (he : 0 ≤ e) (he' : e ≤ 1/4) :
    4*s/3 * amount μ w ≤ (1+defect e (1/s^2)) * amount μ (update a t w) +
      derivativeFee μ s k l a t w + potential μ s k t (update a t w) := by
  have hp := positive_cost hs a ht hm
  have hL : 0 < amount μ (update a t w) := by
    simpa using (lt_div_iff₀ hs).mp (hm.trans_le hp)
  have h := ht.center (a := 1/s^2) hf hc he he' ((le_div_iff₀ (sq_pos_of_pos hs)).mpr
    (by rw [one_mul];exact pow_le_one₀ hs.le hu))
    ((le_div_iff₀ hm).mpr (by simpa using hp))
  rw [energy_eq hs,charge_eq hs,charge_eq hs,spent_eq hs,clicked_eq hs] at h
  exact physical hm hL hs _ _ _ _ _ h

end CountingBounds.Records
end

/-!
# Delayed and immediate local certificates from the Brownian model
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

def Certified (μ : Measure Space) (s e : ℝ) (k l : ℝ → ℝ) (t : ℝ) :=
  ∀ (a : ℝ → Plane), Limited a → ∀ r : Record,
    let w := weight a r t
    (0 ≤ potential μ s k t w ∧ potential μ s k t w ≤ (1551/1000+e)/2 * amount μ w) ∧
    (0 < amount μ w →
      4*s/3 * amount μ w ≤ (1+defect e (1/s^2)) * amount μ (update a t w) +
        derivativeFee μ s k l a t w + potential μ s k t (update a t w))

theorem certified (hw : IsBrownianReal coord W) (hs : 0 < s) (hu : s ≤ 1)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hk : Cheap W b t (1/s)) (y : Plane)
    (hf : Family f k l) (hc : close e f) (he : 0 ≤ e) (he' : e ≤ 1/4) :
    Certified (model W b y) s e k l t := by
  intro a ha r
  have h := test hw hs hb ht hk ha y (a t) r
  exact ⟨price_bounds hs _ h hf hc,fun hm => comparison hs hu _ h hm hf hc he he'⟩

theorem record_certificate (hw : IsBrownianReal coord W) (hs : 0 < s) (hu : s < 1)
    (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ f k l, Family f k l ∧ close e f ∧
    (∀ t, 0 ≤ t → Certified (source (heat 1) W) s e k l t) ∧
    ∃ T : ℝ, 0 ≤ T ∧ ∀ y : Plane, ∀ t, T ≤ t →
      Certified (source (Measure.dirac y) W) s e k l t := by
  obtain ⟨f,k,l,hf,hc⟩ := PairTest.choose he
  obtain ⟨D,hd,hd'⟩ := late hw (precision hs hu)
  refine ⟨f,k,l,hf,hc,fun t ht => ?_,D,hd,fun y t ht => ?_⟩
  · rw [←unit_start hw]
    exact certified hw hs hu.le zero_le_one ht (near hw ht (precision hs hu)) 0 hf hc he.le he'
  rw [←fixed_start W]
  exact certified hw hs hu.le le_rfl (hd.trans ht) (hd' _ ht) y hf hc he.le he'

end CountingBounds.Records
end
