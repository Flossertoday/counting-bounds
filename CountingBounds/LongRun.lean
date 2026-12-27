module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import CountingBounds.Summation.Expected

@[expose] public section

/-!
# A lower rate from a uniform family of linear bounds
-/

noncomputable section
namespace CountingBounds.TwoCopy
open MeasureTheory Filter Real
open scoped ENNReal Topology

/-- Any family of costs with a common bounded defect. No regularity in
the horizon is needed, and infinite costs are allowed. -/
theorem long_run {b K : ℝ} (hK : 0 ≤ K) {C : ℝ → ℝ≥0∞}
    (h : ∀ᶠ t : ℝ in atTop, ENNReal.ofReal (b*t) ≤ C t + ENNReal.ofReal K) :
    ENNReal.ofReal b ≤ liminf (fun t : ℝ => C t / ENNReal.ofReal t) atTop := by
  have hl : Tendsto (fun t : ℝ => b-K/t) atTop (𝓝 b) := by
    have ht : Tendsto (fun t : ℝ => K/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [sub_zero] using (tendsto_const_nhds (x := b)).sub ht
  refine (ENNReal.tendsto_ofReal hl).liminf_eq.ge.trans (liminf_le_liminf ?_)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t hh ht
  rw [show b-K/t = (b*t-K)/t by field_simp,ENNReal.ofReal_div_of_pos ht,ENNReal.ofReal_sub _ hK]
  exact ENNReal.div_le_div_right (tsub_le_iff_right.mpr hh) _

end CountingBounds.TwoCopy
end

/-!
# Approximation from the right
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

theorem fine : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ 1/4 ∧ 0 < 1-e ∧ 1-e < 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with e he he'
  change 0 < e at he
  change e < 1/4 at he'
  exact ⟨he,he'.le,by linarith,by linarith⟩

end CountingBounds.Arrival
end

/-!
# A single delay and invoice valid for all priors and all policies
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

theorem delay (hw : IsBrownianReal coord W) (hs : 0 < s) (hu : s < 1)
    (he : 0 < e) (he' : e ≤ 1/4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : ℝ) (y : Plane) (A : S × Record → ℝ → Plane)
      (Y : Space × S × Γ → Record), Raw P N →
      allowed (trialLaw (source (Measure.dirac y) W) ρ P) N T A Y →
      invoice s e D T ≤ cost (trialLaw (source (Measure.dirac y) W) ρ P) Y := by
  obtain ⟨_,_,_,hf,_,_,D,hd,hc⟩ := record_certificate hw hs hu he he'
  refine ⟨D,hd,?_⟩
  intro T y A Y hn h
  have hh := hc y
  rw [←Direction.fixed_start W y] at h hh ⊢
  exact all_cost hw hn hd hs hu.le he.le hf (fun u hv => hh u hv.1) h

end CountingBounds.Arrival
end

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
# A liminf lower bound from uniform bounds at smaller slopes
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

def slopeBound (s e : ℝ) := 4*s/3 / (1 + defect e (1/s^2))
def credit (s e D : ℝ) := (4*s/3 * D + (1551/1000+e)/2) / (1 + defect e (1/s^2))

theorem credit_pos (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e) (hd : 0 ≤ D) :
    0 ≤ credit s e D := by
  have hp := positive_factor hs hu he
  unfold credit
  positivity

theorem linear_bound (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e) (hd : 0 ≤ D)
    {n : ℝ≥0∞} (h : invoice s e D T ≤ n) :
    ENNReal.ofReal (slopeBound s e * T) ≤ n + ENNReal.ofReal (credit s e D) := by
  by_cases hi : n = ∞
  · simp [hi]
  have hp := positive_factor hs hu he
  have hh : slopeBound s e * T ≤ n.toReal + credit s e D := by
    unfold slopeBound credit
    rw [div_mul_eq_mul_div,←sub_le_iff_le_add,←sub_div,div_le_iff₀ hp]
    linarith [real_bound hs hu he hi h]
  have hh' := ENNReal.ofReal_le_ofReal hh
  rwa [ENNReal.ofReal_add ENNReal.toReal_nonneg (credit_pos hs hu he hd),
    ENNReal.ofReal_toReal hi] at hh'

theorem asymptotic {C : ℝ → ℝ≥0∞}
    (h : ∀ e : ℝ, 0 < e → e ≤ 1/4 → 0 < 1-e → 1-e < 1 →
      ∃ D, 0 ≤ D ∧ ∀ᶠ T in atTop, invoice (1-e) e D T ≤ C T) :
    ENNReal.ofReal (4/3) ≤ liminf (fun T => C T / ENNReal.ofReal T) atTop := by
  have hs : Tendsto (fun e => slopeBound (1-e) e) (𝓝[>] 0) (𝓝 (4/3)) := by
    have hc : ContinuousAt (fun e => slopeBound (1-e) e) 0 := by
      unfold slopeBound defect
      fun_prop (disch := norm_num)
    have hx : slopeBound (1-0) 0 = 4/3 := by norm_num [slopeBound,defect]
    rw [←hx]
    exact hc.continuousWithinAt.tendsto
  refine le_of_tendsto (ENNReal.tendsto_ofReal hs) ?_
  filter_upwards [fine] with e he
  obtain ⟨D,hd,hb⟩ := h e he.1 he.2.1 he.2.2.1 he.2.2.2
  refine TwoCopy.long_run (credit_pos he.2.2.1 he.2.2.2.le he.1.le hd) ?_
  exact hb.mono fun _ => linear_bound he.2.2.1 he.2.2.2.le he.1.le hd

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
# The lower rate for every prior, allowing horizon-dependent decisions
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

theorem uniform_rate (hw : IsBrownianReal coord W) (hn : Raw P N)
    (A : ℝ → S × Record → ℝ → Plane) (Y : ℝ → Space × S × Γ → Record)
    (h : ∀ T, 0 < T → allowed (trialLaw (source p W) ρ P) N T (A T) (Y T)) :
    ENNReal.ofReal (4/3) ≤ liminf
      (fun T => cost (trialLaw (source p W) ρ P) (Y T) / ENNReal.ofReal T) atTop := by
  apply asymptotic
  intro e he he' hs hu
  obtain ⟨D,hD,hc⟩ := delay (P := P) (N := N) (ρ := ρ) hw hs hu he he'
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact lift_position (h T ht) (fun y => hc T y (A T) (Y T) hn)

theorem rate_pair (hw : IsBrownianReal coord W) (hn : Raw P N)
    (A : ℝ → S × Record → ℝ → Plane) (Y : ℝ → Space × S × Γ → Record)
    (h : ∀ T, 0 < T → Link.reads (trialLaw (source p W) ρ P) N T (A T) (Y T)) :
    let M := trialLaw (source p W) ρ P
    ENNReal.ofReal (4/3) ≤ liminf (fun T => cost M (Y T) / ENNReal.ofReal T) atTop ∧
      ENNReal.ofReal (4/3) ≤ liminf
        (fun T => Link.charge M T (A T) (Y T) / ENNReal.ofReal T) atTop := by
  have hh := fun T ht => (reads_check hn).mp (h T ht)
  have hh' := uniform_rate hw hn A Y (fun T ht => (hh T ht).1)
  refine ⟨hh',hh'.trans_eq (liminf_congr ?_)⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [(hh T ht).2]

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

theorem count_lower (hw : IsBrownianReal coord W) (hn : Raw P N) :
    ENNReal.ofReal (4/3) ≤ sInf (Prod.fst '' outcomes.{i} p W P N) := by
  apply le_sInf
  rintro _ ⟨z,⟨S,_,ρ,A,Y,hρ,hY,he,_⟩,rfl⟩
  rw [he]
  exact (rate_pair hw hn (fun _ => A) Y hY).1.trans liminf_le_limsup

omit [IsProbabilityMeasure W] [IsProbabilityMeasure p] in
theorem same_set (hn : Raw P N) :
    Prod.fst '' outcomes.{i} p W P N = Prod.snd '' outcomes.{i} p W P N :=
  image_congr fun _ hz => equality hn hz

end CountingBounds.Arrival
end

/-!
# Long-run lower bound with both physical objectives and an explicit Poisson law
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

/-- Each admissible policy uses one measurable seed and one predictable action for all
horizons. Both coordinates are defined before optimization, using actual ordered counts
and actual quadratic errors. The finite second moment is needed only for nonemptiness. -/
theorem four_thirds (brownian : IsBrownianReal (fun t (w : DriverPath) => w.w t) W)
    (N : Γ → Measure (ℝ × ℝ)) (readN : Measurable N)
    (poisson : ∀ (ι : Type) [Fintype ι] (D : ι → Set (ℝ × ℝ)),
      (∀ i, MeasurableSet (D i)) → (∀ i, Bornology.IsBounded (D i)) →
      (∀ i, D i ⊆ Ioi 0 ×ˢ Ioi 0) → Pairwise (Function.onFun Disjoint D) →
      ∀ k : ι → ℕ, P {ω | ∀ i, N ω (D i) = k i} =
        ∏ i, let a := (volume.prod volume) (D i)
             ENNReal.ofReal (Real.exp (-a.toReal)) * a ^ k i / (k i).factorial)
    (moment : (∫⁻ z, ENNReal.ofReal (z.1^2+z.2^2) ∂p) < ∞) :
    let z := outcomes.{i} p W P N
    z.Nonempty ∧ Prod.fst '' z = Prod.snd '' z ∧
      ENNReal.ofReal (4/3) ≤ sInf (Prod.fst '' z) ∧
      ENNReal.ofReal (4/3) ≤ sInf (Prod.snd '' z) := by
  have hn : Raw P N := by
    refine ⟨readN,?_⟩
    intro ι _ D hm hb hq hd k
    rw [poisson ι D hm hb hq hd k]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Points.poisson,Points.area,ex,div_eq_mul_inv]
    ac_rfl
  have eq := same_set.{i} (p := p) (W := W) hn
  have hl := count_lower.{i} (p := p) brownian hn
  exact ⟨nonempty brownian hn moment.ne,eq,hl,hl.trans_eq (congrArg sInf eq)⟩

end CountingBounds.Arrival
end
