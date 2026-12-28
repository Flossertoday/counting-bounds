module

public import CountingBounds.Summation.Expected
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

@[expose] public section

/-!
# Comparison with the two real-coordinate errors, finite horizon
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T : ℝ} {r : Record} {n : ℕ}

open Records PairTest
variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {μ : Measure Space} [IsProbabilityMeasure μ] {s e b : ℝ} {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

omit [IsProbabilityMeasure μ] in
theorem reads_check (hn : Raw P N) :
    Link.reads (trialLaw μ ρ P) N T A Y ↔ allowed (trialLaw μ ρ P) N T A Y ∧
      Link.charge (trialLaw μ ρ P) T A Y = cost (trialLaw μ ρ P) Y := by
  unfold Link.reads allowed Link.charge cost
  simp only [Link.squared_check,mem_Ioc,and_assoc,lt_top_iff_ne_top]
  constructor
  · rintro ⟨ha,hy,he,hf⟩
    have hh := Compensation.count (ρ := ρ) (μ := μ) (T := T) hn ha hy
      (by simpa only [mem_Ioc,and_assoc] using he)
    exact ⟨ha,hy,he,hh.trans_ne hf,hh.symm⟩
  · rintro ⟨ha,hy,he,hf,hc⟩
    exact ⟨ha,hy,he,hc.trans_ne hf⟩

end CountingBounds.Arrival
end

/-!
# Mixing over the starting point
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T : ℝ} {r : Record} {n : ℕ}

open Records PairTest
variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {μ : Measure Space} [IsProbabilityMeasure μ] {s e b : ℝ} {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

theorem lift_position {v : ℝ≥0∞} (h : allowed (trialLaw (source p W) ρ P) N T A Y)
    (hc : ∀ y : Plane, allowed (trialLaw (source (Measure.dirac y) W) ρ P) N T A Y →
      v ≤ cost (trialLaw (source (Measure.dirac y) W) ρ P) Y) :
    v ≤ cost (trialLaw (source p W) ρ P) Y := by
  have hm : Measurable (fun x => ((Y x).1 : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (length_meas.comp h.2.1)
  change v ≤ ∫⁻ x, ((Y x).1 : ℝ≥0∞) ∂(source p W).prod (ρ.prod P)
  rw [mix_eq (ρ.prod P) W p hm]
  have he : v = ∫⁻ _ : Plane, v ∂p := by simp
  refine he.trans_le (lintegral_mono_ae ?_)
  filter_upwards [full (ρ.prod P) W p h.2.2.1] with y hy
  by_cases hi : cost (trialLaw (source (Measure.dirac y) W) ρ P) Y = ∞
  · exact le_top.trans_eq hi.symm
  exact hc y ⟨h.1,h.2.1,hy,hi⟩

end CountingBounds.Arrival
end

/-!
# A single predictable policy with an admissible record on every finite interval
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T : ℝ} {r : Record} {n : ℕ}

open Records PairTest
variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {μ : Measure Space} [IsProbabilityMeasure μ] {s e b : ℝ} {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

omit [IsProbabilityMeasure p] in
theorem initial_second (W : Measure DriverPath) [IsProbabilityMeasure W]
    (hp : (∫⁻ x, ENNReal.ofReal (q x) ∂p) ≠ ∞) :
    (∫⁻ x, ENNReal.ofReal (q x.1) ∂source p W) ≠ ∞ := by
  rw [←lintegral_map (f := fun x => ENNReal.ofReal (q x)) measurable_q.ennreal_ofReal
    measurable_fst,source,Measure.map_fst_prod,measure_univ,one_smul]
  exact hp

theorem possible (ρ : Measure S) [IsProbabilityMeasure ρ]
    (hw : IsBrownianReal coord W) (hn : Raw P N)
    (hp : (∫⁻ x, ENNReal.ofReal (q x) ∂p) ≠ ∞) :
    ∃ Y : ℝ → Space × S × Γ → Record, ∀ T, 0 < T →
      Link.reads (trialLaw (source p W) ρ P) N T (fun _ _ => 0) (Y T) := by
  let A := fun (_ : S × Record) (_ : ℝ) => (0 : Plane)
  have ha : Measurable[Canonical.predictable S] (Function.uncurry A) := measurable_const
  have hb (T : ℝ) : Solve.Bounded T A := fun _ => ⟨0,fun _ _ _ => by simp [q,A]⟩
  choose Y hy ht using fun T => Solve.bounded_solution (source p W) ρ hn ha (hb T)
  refine ⟨Y,fun T hT => ?_⟩
  have hi : cost (trialLaw (source p W) ρ P) (Y T) ≠ ∞ := by
    refine (Compensation.count (T := T) hn ha (hy T) (ht T)).trans_ne ?_
    simp only [A,sub_zero]
    exact general_base ρ P hw hT.le (initial_second W hp)
  have h : allowed (trialLaw (source p W) ρ P) N T A (Y T) := ⟨ha,hy T,ht T,hi⟩
  refine (reads_check hn).mpr ⟨h,?_⟩
  unfold Link.charge
  simp_rw [Link.squared_check]
  exact Trim.total_cost hn h

end CountingBounds.Arrival
end

/-!
# Both original long-run objectives with arbitrary independent randomization
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

universe i j
open Early
open Trim (trialLaw)
variable {Γ : Type j} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {p : Measure Plane} [IsProbabilityMeasure p]

def outcomes (p : Measure Plane) (W : Measure DriverPath) (P : Measure Γ)
    (N : Γ → Measure Plane) : Set (ℝ≥0∞ × ℝ≥0∞) :=
  {z | ∃ (S : Type i) (_m : MeasurableSpace S) (ρ : Measure S)
      (A : S × Record → ℝ → Plane) (Y : ℝ → Space × S × Γ → Record),
    let M := (p.prod (W.prod W)).prod (ρ.prod P)
    IsProbabilityMeasure ρ ∧ (∀ T, 0 < T → Link.reads M N T A (Y T)) ∧
      z.1 = limsup (fun T => (∫⁻ x, ((Y T x).1 : ℝ≥0∞) ∂M) / ENNReal.ofReal T) atTop ∧
      z.2 = limsup (fun T => Link.charge M T A (Y T) / ENNReal.ofReal T) atTop}

omit [IsProbabilityMeasure W] [IsProbabilityMeasure p] in
theorem equality (hn : Raw P N) {z : ℝ≥0∞ × ℝ≥0∞}
    (h : z ∈ outcomes.{i} p W P N) : z.1 = z.2 := by
  obtain ⟨S,_,ρ,A,Y,hρ,hY,h₁,h₂⟩ := h
  rw [h₁,h₂]
  apply limsup_congr
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [((reads_check hn).mp (hY T hT)).2]
  rfl

omit [IsProbabilityMeasure W] [IsProbabilityMeasure p] in
theorem same_set (hn : Raw P N) :
    Prod.fst '' outcomes.{i} p W P N = Prod.snd '' outcomes.{i} p W P N :=
  image_congr fun _ hz => equality hn hz

end CountingBounds.Arrival
end

/-!
# Feasibility for priors with finite second moment
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

universe i j
open Early
open Trim (trialLaw)
variable {Γ : Type j} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {p : Measure Plane} [IsProbabilityMeasure p]

theorem nonempty (hw : IsBrownianReal coord W) (hn : Raw P N)
    (hp : (∫⁻ x, ENNReal.ofReal (q x) ∂p) ≠ ∞) :
    (outcomes.{i} p W P N).Nonempty := by
  obtain ⟨Y,hY⟩ := possible Link.emptySeed.{i} hw hn hp
  exact ⟨(_, _),_,_,Link.emptySeed.{i},fun _ _ => 0,Y,inferInstance,hY,rfl,rfl⟩

end CountingBounds.Arrival
end
