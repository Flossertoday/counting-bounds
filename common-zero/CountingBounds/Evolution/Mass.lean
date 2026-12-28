module

public import CountingBounds.Gaussian.Endpoint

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

end

theorem time_rate (ha : Measurable a) : Measurable (Function.uncurry (rate a)) :=
  measurable_q.comp (signal_meas.sub (ha.comp measurable_fst))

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
variable {u : ℝ}

def due (a : ℝ → Plane) (r : Record) (t : ℝ) :=
  update a t (weight a r t)

theorem due_int (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) (ha : Measurable a)
    (r : Record) (t : ℝ) : Integrable (due a r t) (model W b y) :=
  ((weight_mom hw b y ha r t).mul (rate_mom hw b y a t)).int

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

end CountingBounds.Records
end

/-!
# Measurability of masses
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
variable {u : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → ℝ} {H : Ω → Space → ℝ} [SFinite μ]

theorem read_amount (μ : Measure Space) [SFinite μ] (h : Measurable (Function.uncurry H)) :
    Measurable (fun x => amount μ (H x)) :=
  (StronglyMeasurable.integral_prod_right h.stronglyMeasurable).measurable

end CountingBounds.Records
end
