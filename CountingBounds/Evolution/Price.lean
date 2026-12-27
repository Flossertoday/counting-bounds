module

public import CountingBounds.Evolution.Killed

@[expose] public section

/-!
# Borel dependence of the real likelihood on the path, command, record and time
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
open Balance
variable {u : ℝ}

section
variable {Ω : Type*} [MeasurableSpace Ω] {A : Ω → ℝ → Plane} {R : Ω → Record}
    {X : Ω → Space} {U : Ω → ℝ}

theorem over_record {F : Ω → ℝ → ℝ}
    (hf : Measurable (Function.uncurry F)) (hr : Measurable R) :
    Measurable (fun x => ∏ i, F x ((R x).2 i)) := by
  have hm : Measurable (fun p : Ω × Record => ∏ i, F p.1 (p.2.2 i)) := by
    apply by_length_right
    intro n
    refine Finset.measurable_fun_prod (f := fun (i : Fin n) (p : Ω × (Fin n → ℝ)) =>
      F p.1 (p.2 i)) Finset.univ ?_
    exact fun i _ => hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact hm.comp (measurable_id.prodMk hr)

theorem read_rate (hA : Measurable (Function.uncurry A)) (hu : Measurable U) (hx : Measurable X) :
    Measurable (fun p => rate (A p) (U p) (X p)) :=
  measurable_q.comp ((signal_meas.comp (hu.prodMk hx)).sub
    (hA.comp (measurable_id.prodMk hu)))

theorem read_weight (hA : Measurable (Function.uncurry A)) (hr : Measurable R)
    (hu : Measurable U) (hx : Measurable X) :
    Measurable (fun p => weight (A p) (R p) (U p) (X p)) := by
  let F := fun p t => rate (A p) t (X p)
  have hm : Measurable (Function.uncurry F) :=
    measurable_q.comp ((signal_meas.comp (measurable_snd.prodMk (hx.comp measurable_fst))).sub hA)
  have h₁ := over_record hm hr
  have h₂ := variableIntegral (A := fun _ => 0) measurable_const hu hm
  exact (Real.continuous_exp.measurable.comp h₂.neg).mul h₁

end

theorem time_rate (ha : Measurable a) : Measurable (Function.uncurry (rate a)) :=
  measurable_q.comp (signal_meas.sub (ha.comp measurable_fst))

theorem time_weight (ha : Measurable a) (r : Record) :
    Measurable (Function.uncurry (weight a r)) :=
  read_weight (A := fun _ => a) (ha.comp measurable_snd) measurable_const
    measurable_fst measurable_snd

theorem time_update (ha : Measurable a) (r : Record) :
    Measurable (Function.uncurry (fun t => update a t (weight a r t))) :=
  (time_weight ha r).mul (time_rate ha)

end CountingBounds.Records
end

/-!
# The loss of a fixed-record density is exactly its click density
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
open Balance
variable {u : ℝ}

def due (a : ℝ → Plane) (r : Record) (t : ℝ) :=
  update a t (weight a r t)

theorem due_pos (a : ℝ → Plane) (r : Record) (t : ℝ) (x : Space) : 0 ≤ due a r t x :=
  mul_nonneg (weight_pos _ _ _ _) (rate_pos _ _ _)

theorem due_int (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) (ha : Measurable a)
    (r : Record) (t : ℝ) : Integrable (due a r t) (model W b y) :=
  ((weight_mom hw b y ha r t).mul (rate_mom hw b y a t)).int

theorem due_time (ha : Limited a) (r : Record) (ht : 0 ≤ t) (x : Space) :
    IntegrableOn (fun u => due a r u x) (Ioc 0 t) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (rate_int ha ht x)
  have hm : Measurable (fun u => due a r u x) :=
    (time_update ha.1 r).comp measurable_prodMk_right
  refine (hi.const_mul (fixed a r x)).mono' hm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (due_pos _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (weight_le _ _ _ _) (rate_pos _ _ _)

theorem survival (ha : Limited a) (r : Record) (ht : 0 ≤ t) (x : Space) :
    Primitive (fun u => weight a r u x) (fun u => -due a r u x) 0 t := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (due_time ha r ht x).neg,
    fun u hu => ?_⟩
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mp (rate_int ha hu.1 x)
  have he := Link.decay hu.1 (fun v => rate_pos a v x) hi
  have h₀ : weight a r 0 x = fixed a r x := by simp [weight,Polar.cost]
  have hj : (∫ v in Ioc 0 u, due a r v x) = fixed a r x *
      (∫ v in Ioc 0 u, rate a v x * exp (-(∫ w in Ioc 0 v, rate a w x))) := by
    rw [←integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun v => by
      simp only [due,update,weight,Polar.cost,rate]
      ring)
  dsimp only
  rw [h₀,intervalIntegral.integral_of_le hu.1,integral_neg,hj,weight]
  simp only [rate,Polar.cost] at he ⊢
  linear_combination -fixed a r x * he

theorem falling (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane)
    (ha : Limited a) (r : Record) (ht : 0 ≤ t) :
    Falling (model W b y) (weight a r) (due a r) 0 t :=
  ⟨ht,time_weight ha.1 r,time_update ha.1 r,weight_pos a r,due_pos a r,
   fun u => (weight_mom hw b y ha.1 r u).int,due_int hw b y ha.1 r,survival ha r ht⟩

end CountingBounds.Records
end

/-!
# Zero terminal mass annihilates the full fixed-record density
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
open Balance
variable {u : ℝ}

theorem vanish (hi : Integrable (weight a r T) μ) (hz : amount μ (weight a r T) = 0)
    (u : ℝ) : amount μ (weight a r u) = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg (weight_pos a r T) hi).mp hz
  have h : weight a r u =ᵐ[μ] 0 := by
    filter_upwards [he] with x hx
    change exp _ * fixed a r x = 0 at hx
    have hh := (mul_eq_zero.mp hx).resolve_left (exp_pos _).ne'
    simp only [weight,hh,mul_zero,Pi.zero_apply]
  exact (integral_congr_ae h).trans (integral_zero ..)

theorem mark (r : Record) (u : ℝ) : ∃ y : Record, ∀ a, weight a y u = due a r u := by
  refine ⟨stamp (r.1+1) (Fin.snoc r.2 u),fun a => ?_⟩
  funext x
  simp only [weight,fixed,stamp,due,update,Fin.prod_univ_castSucc,Fin.snoc_last,
    Fin.snoc_castSucc,mul_assoc]

theorem after (h : Certified μ s e k l u) (ha : Limited a) (r : Record) :
    0 ≤ potential μ s k u (due a r u) ∧
    potential μ s k u (due a r u) ≤ (1551/1000+e)/2 * amount μ (due a r u) := by
  obtain ⟨y,hy⟩ := mark r u
  rw [←hy]
  exact (h a ha y).1

theorem local_cost (h : Certified μ s e k l u) (ha : Limited a) (r : Record)
    (hd : 0 ≤ 1+defect e (1/s^2)) :
    4*s/3 * amount μ (weight a r u) ≤ (1+defect e (1/s^2)) * amount μ (due a r u) +
      derivativeFee μ s k l a u (weight a r u) + potential μ s k u (due a r u) := by
  have hm : 0 ≤ amount μ (weight a r u) := integral_nonneg (weight_pos a r u)
  rcases hm.eq_or_lt with hz|hp
  · rw [derivativeFee,←hz]
    simp only [mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,div_zero,add_zero]
    exact add_nonneg (mul_nonneg hd (integral_nonneg (due_pos a r u))) (after h ha r).1
  exact (h a ha r).2 hp

end CountingBounds.Records
end

/-!
# The product likelihood and its exact loss after the last time stamp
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
open Balance
variable {u : ℝ}

def pair (a : ℝ → Plane) (r : Record) (t : ℝ) := twice (weight a r t)
def debit (a : ℝ → Plane) (r : Record) (t : ℝ) (x : Twins) := pair a r t x * both a t x

theorem double_weight (ha : Measurable a) (r : Record) :
    Measurable (Function.uncurry (pair a r)) :=
  ((time_weight ha r).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((time_weight ha r).comp (measurable_fst.prodMk measurable_snd.snd))

set_option maxHeartbeats 700000 in
theorem double_loss (ha : Measurable a) (r : Record) :
    Measurable (Function.uncurry (debit a r)) :=
  (double_weight ha r).mul
    (((time_rate ha).comp (measurable_fst.prodMk measurable_snd.fst)).add
      ((time_rate ha).comp (measurable_fst.prodMk measurable_snd.snd)))

theorem pair_pos (a : ℝ → Plane) (r : Record) (t : ℝ) (x : Twins) :
    0 ≤ pair a r t x := mul_nonneg (weight_pos _ _ _ _) (weight_pos _ _ _ _)

theorem debit_pos (a : ℝ → Plane) (r : Record) (t : ℝ) (x : Twins) :
    0 ≤ debit a r t x :=
  mul_nonneg (pair_pos _ _ _ _) (add_nonneg (rate_pos _ _ _) (rate_pos _ _ _))

theorem debit_eq (a : ℝ → Plane) (r : Record) (t : ℝ) (x : Twins) :
    debit a r t x = due a r t x.1 * weight a r t x.2 + weight a r t x.1 * due a r t x.2 := by
  unfold debit pair twice both due update
  ring

theorem pair_falling (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane)
    (ha : Limited a) (r : Record) (ht : 0 ≤ t) :
    Falling (FreeHeat.law (originLaw W b y) W) (pair a r) (debit a r) 0 t := by
  have h := falling hw b y ha r ht
  refine ⟨ht,double_weight ha.1 r,double_loss ha.1 r,pair_pos a r,debit_pos a r,
    fun u => (h.Fi u).mul_prod (h.Fi u),fun u => ?_,fun x => ?_⟩
  · rw [funext (debit_eq a r u)]
    exact ((h.gi u).mul_prod (h.Fi u)).add ((h.Fi u).mul_prod (h.gi u))
  apply (product_primitive ht (h.path x.1) (h.path x.2)).congr ht (fun _ _ => rfl)
  intro u _
  simp only [debit_eq]
  ring

end CountingBounds.Records
end

/-!
# Measurability of masses, normalized prices and click prices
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
open Balance
variable {u : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → ℝ} {H : Ω → Space → ℝ} [SFinite μ]

theorem read_amount (μ : Measure Space) [SFinite μ] (h : Measurable (Function.uncurry H)) :
    Measurable (fun x => amount μ (H x)) :=
  (StronglyMeasurable.integral_prod_right h.stronglyMeasurable).measurable

theorem read_twice (h : Measurable (Function.uncurry H)) :
    Measurable (fun p : Ω × Twins => twice (H p.1) p.2) :=
  (h.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (h.comp (measurable_fst.prodMk measurable_snd.snd))

theorem read_charge (μ : Measure Space) [SFinite μ] (s : ℝ) (hk : Continuous k)
    (hu : Measurable U) (h : Measurable (Function.uncurry H)) :
    Measurable (fun x => charge μ s k (U x) (H x)) := by
  have hm := (read_twice h).mul ((kernel_joint hk s).comp
    ((hu.comp measurable_fst).prodMk measurable_snd))
  exact (StronglyMeasurable.integral_prod_right hm.stronglyMeasurable).measurable

theorem read_price (μ : Measure Space) [SFinite μ] (s : ℝ) (hk : Continuous k)
    (hu : Measurable U) (h : Measurable (Function.uncurry H)) :
    Measurable (fun x => potential μ s k (U x) (H x)) :=
  (read_charge μ s hk hu h).div (measurable_const.mul (read_amount μ h))

theorem due_price (μ : Measure Space) [SFinite μ] (s : ℝ) (hk : Continuous k)
    (ha : Measurable a) (r : Record) :
    Measurable (fun u => potential μ s k u (due a r u)) :=
  read_price μ s hk measurable_id (time_update ha r)

theorem after_int (hk : Continuous k) (ha : Limited a) (r : Record)
    (h : ∀ u ∈ Ioc t T, Certified μ s e k l u)
    (hi : IntegrableOn (fun u => amount μ (due a r u)) (Ioc t T)) :
    IntegrableOn (fun u => potential μ s k u (due a r u)) (Ioc t T) := by
  apply (hi.const_mul ((1551/1000+e)/2)).mono' (due_price μ s hk ha.1 r).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hab := after (h u hu) ha r
  rw [Real.norm_eq_abs,abs_of_nonneg hab.1]
  exact hab.2

end CountingBounds.Records
end

/-!
# The continuous drift and price change between two clicks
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
open Balance
variable {u : ℝ}

theorem known_rate (a : ℝ → Plane) (h : u ≤ t) : Measurable[past t] (rate a u) :=
  measurable_q.comp (((Drivers.read u).mono (past_mono h) le_rfl).sub measurable_const)

theorem known_weight (hw : IsBrownianReal coord W) (ha : Measurable a) (ht : 0 ≤ t)
    (hr : ∀ i, r.2 i ≤ t) : Measurable[past t] (weight a r t) := by
  have hc : Measurable[past t] (Polar.cost t a) := by
    have h := (planar hw (Measure.dirac (0:Plane))).cost_past ha 0 ht
    unfold Brownian.cost at h
    rw [zero_add] at h
    simp_rw [intervalIntegral.integral_of_le ht] at h
    exact h
  exact (continuous_exp.measurable.comp hc.neg).mul
    (Finset.measurable_prod _ fun i _ => known_rate a (hr i))

theorem known_pair (hw : IsBrownianReal coord W) (ha : Measurable a) (ht : 0 ≤ t)
    (hr : ∀ i, r.2 i ≤ t) : Measurable[FreeHeat.pairedPast t] (pair a r t) := by
  have h := FreeHeat.lift (known_weight hw ha ht hr)
  exact h.fst.mul h.snd

theorem known_debit (hw : IsBrownianReal coord W) (ha : Measurable a) (ht : 0 ≤ t)
    (hr : ∀ i, r.2 i ≤ t) : Measurable[FreeHeat.pairedPast t] (debit a r t) := by
  have h := FreeHeat.lift (known_rate a (le_refl t))
  exact (known_pair hw ha ht hr).mul (h.fst.add h.snd)

theorem evolution (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) (ha : Limited a)
    (ht : 0 ≤ t) (hT : t ≤ T) (hr : ∀ i, r.2 i ≤ t) (hs : 0 < s)
    (hf : Family f k l) :
    Primitive (fun u => charge (model W b y) s k u (weight a r u))
      (fun u => drift (model W b y) s k l a u (weight a r u)) t T := by
  have h := (pair_falling hw b y ha r (ht.trans hT)).part ht hT le_rfl
  exact killed hw hs ht hf h
    (fun _ hu => known_pair hw ha.1 (ht.trans hu.1) (fun i => (hr i).trans hu.1))
    (fun _ hu => known_debit hw ha.1 (ht.trans hu.1) (fun i => (hr i).trans hu.1))

end CountingBounds.Records
end

/-!
# Integrating a signed price inequality into a nonnegative one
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
open Balance
variable {u : ℝ}

theorem ledger {M L F B d : ℝ → ℝ} {c g : ℝ}
    (hc : 0 ≤ c) (hg : 0 ≤ g) (hm : ∀ u, 0 ≤ M u) (hl : ∀ u, 0 ≤ L u)
    (hf : ∀ u ∈ Icc t T, 0 ≤ F u) (hb : ∀ u ∈ Ioc t T, 0 ≤ B u)
    (hT : t ≤ T) (hM : IntegrableOn M (Ioc t T)) (hL : IntegrableOn L (Ioc t T))
    (hB : IntegrableOn B (Ioc t T))
    (hd : IntegrableOn d (Ioc t T) ∧ (∫ u in Ioc t T, d u) = F T - F t)
    (he : ∀ u ∈ Ioc t T, c*M u ≤ g*L u+d u+B u) :
    ENNReal.ofReal c * (∫⁻ u in Ioc t T, ENNReal.ofReal (M u)) + ENNReal.ofReal (F t) ≤
    ENNReal.ofReal g * (∫⁻ u in Ioc t T, ENNReal.ofReal (L u)) + ENNReal.ofReal (F T) +
      ∫⁻ u in Ioc t T, ENNReal.ofReal (B u) := by
  have h := integral_mono_ae (hM.const_mul c) (((hL.const_mul g).add hd.1).add hB)
    ((ae_restrict_mem measurableSet_Ioc).mono he)
  change (∫ u in Ioc t T, c*M u) ≤ ∫ u in Ioc t T, g*L u+d u+B u at h
  have hi : IntegrableOn (fun u => g*L u+d u) (Ioc t T) := (hL.const_mul g).add hd.1
  rw [integral_add hi hB,
    integral_add (hL.const_mul g) hd.1,integral_const_mul,integral_const_mul,hd.2] at h
  have h₁ := ae_of_all (window t T) hm
  have h₂ := ae_of_all (window t T) hl
  have h₃ := (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono hb
  have i₁ := integral_nonneg_of_ae h₁
  have i₂ := integral_nonneg_of_ae h₂
  have i₃ := integral_nonneg_of_ae h₃
  have j₁ := hf _ ⟨le_rfl,hT⟩
  have j₂ := hf _ ⟨hT,le_rfl⟩
  unfold window at *
  rw [←ofReal_integral_eq_lintegral_ofReal hM h₁,
    ←ofReal_integral_eq_lintegral_ofReal hL h₂,
    ←ofReal_integral_eq_lintegral_ofReal hB h₃,
    ←ENNReal.ofReal_mul hc,←ENNReal.ofReal_mul hg,
    ←ENNReal.ofReal_add (mul_nonneg hc i₁) j₁,
    ←ENNReal.ofReal_add (mul_nonneg hg i₂) j₂,
    ←ENNReal.ofReal_add (add_nonneg (mul_nonneg hg i₂) j₂) i₃]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end CountingBounds.Records
end

/-!
# The signed derivative fee integrates to the full price change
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
open Balance
variable {u : ℝ}

theorem change_fee (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) (ha : Limited a)
    (ht : 0 ≤ t) (hT : t ≤ T) (hr : ∀ i, r.2 i ≤ t) (hs : 0 < s)
    (hf : Family f k l) :
    let μ := model W b y
    let d := fun u => derivativeFee μ s k l a u (weight a r u)
    IntegrableOn d (Ioc t T) ∧ (∫ u in Ioc t T, d u) =
      potential μ s k T (weight a r T) - potential μ s k t (weight a r t) := by
  let ν := model W b y
  have h := (falling hw b y ha r (ht.trans hT)).part ht hT le_rfl
  have hm : 0 ≤ amount ν (weight a r T) := integral_nonneg (weight_pos a r T)
  rcases hm.eq_or_lt with hz|hp
  · have he := vanish (h.Fi T) hz.symm
    dsimp only
    simp [derivativeFee,potential,he]
  have hG : ∀ u ∈ Icc t T, amount ν (weight a r T) ≤ amount ν (weight a r u) := by
    intro u hu
    exact integral_mono (h.Fi _) (h.Fi _) ((h.part hu.1 hu.2 le_rfl).le ⟨hu.2,le_rfl⟩)
  exact quotient hT hp hG (evolution hw b y ha ht hT hr hs hf) h.expect

end CountingBounds.Records
end

/-!
# A record balance with no posterior or forward equation hypothesis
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
open Balance
variable {u : ℝ}

def capital (e : ℝ) := ENNReal.ofReal ((1551/1000+e)/2)
def pace (s : ℝ) := ENNReal.ofReal (4*s/3)
def factor (s e : ℝ) := ENNReal.ofReal (1+defect e (1/s^2))

def mass (μ : Measure Space) (a : ℝ → Plane) (r : Record) (u : ℝ) :=
  ENNReal.ofReal (amount μ (weight a r u))
def loss (μ : Measure Space) (a : ℝ → Plane) (r : Record) (u : ℝ) :=
  ENNReal.ofReal (amount μ (due a r u))
def price (μ : Measure Space) (s : ℝ) (k : ℝ → ℝ) (a : ℝ → Plane) (r : Record) (u : ℝ) :=
  ENNReal.ofReal (potential μ s k u (weight a r u))
def click (μ : Measure Space) (s : ℝ) (k : ℝ → ℝ) (a : ℝ → Plane) (r : Record) (u : ℝ) :=
  ENNReal.ofReal (potential μ s k u (due a r u))

theorem price_le (h : Certified μ s e k l u) (ha : Limited a) (r : Record) :
    price μ s k a r u ≤ capital e * mass μ a r u :=
  (ENNReal.ofReal_le_ofReal (h a ha r).1.2).trans_eq
    (ENNReal.ofReal_mul' (integral_nonneg (weight_pos _ _ _)))

theorem click_le (h : Certified μ s e k l u) (ha : Limited a) (r : Record) :
    click μ s k a r u ≤ capital e * loss μ a r u :=
  (ENNReal.ofReal_le_ofReal (after h ha r).2).trans_eq
    (ENNReal.ofReal_mul' (integral_nonneg (due_pos _ _ _)))

theorem signed_factor (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e) :
    0 ≤ 1+defect e (1/s^2) := by
  have h : 1 ≤ 1/s^2 := (le_div_iff₀ (sq_pos_of_pos hs)).mpr
    (by rw [one_mul];exact pow_le_one₀ hs.le hu)
  unfold defect
  linarith

theorem record_balance (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) (ha : Limited a)
    (ht : 0 ≤ t) (hT : t ≤ T) (hr : ∀ i, r.2 i ≤ t) (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e)
    (hf : Family f k l) (h : ∀ u ∈ Icc t T, Certified (model W b y) s e k l u) :
    let ν := model W b y
    pace s * (∫⁻ u in Ioc t T, mass ν a r u) + price ν s k a r t ≤
      factor s e * (∫⁻ u in Ioc t T, loss ν a r u) + price ν s k a r T +
        ∫⁻ u in Ioc t T, click ν s k a r u := by
  let ν := model W b y
  have h₀ := (falling hw b y ha r (ht.trans hT)).part ht hT le_rfl
  have hi : IntegrableOn (fun u => amount ν (due a r u)) (Ioc t T) :=
    h₀.total.integral_prod_left
  have h' := fun u hu => h u (Ioc_subset_Icc_self hu)
  exact ledger (M := fun u => amount ν (weight a r u)) (L := fun u => amount ν (due a r u))
    (F := fun u => potential ν s k u (weight a r u)) (B := fun u => potential ν s k u (due a r u))
    (c := 4*s/3) (by positivity) (signed_factor hs hu he)
    (fun u => integral_nonneg (weight_pos a r u)) (fun u => integral_nonneg (due_pos a r u))
    (fun u hu => ((h u hu) a ha r).1.1) (fun u hu => (after (h' u hu) ha r).1) hT
    h₀.band.integral_prod_left hi (after_int hf.cont.1 ha r h' hi)
    (change_fee hw b y ha ht hT hr hs hf)
    (fun u hv => local_cost (h' u hv) ha r (signed_factor hs hu he))

end CountingBounds.Records
end
