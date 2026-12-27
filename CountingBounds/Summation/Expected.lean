module

public import CountingBounds.Summation.Append

@[expose] public section

/-!
# Both starting families supply the free integrability needed for unbounded controls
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

def reset (x : Space) : Space := (0,x.2)

theorem reset_meas : Measurable reset := measurable_const.prodMk measurable_snd

theorem reset_law (p : Measure Plane) [IsProbabilityMeasure p] (W : Measure DriverPath) [SFinite W] :
    (source p W).map reset = zeroLaw W := by
  change (p.prod (W.prod W)).map (Prod.map (fun _ => (0 : Plane)) id) = _
  rw [←Measure.map_prod_map _ _ measurable_const measurable_id,Measure.map_id,Measure.map_const,
    measure_univ,one_smul]

theorem majorize (T : ℝ) (x : Space) :
    Trim.free T x ≤ 2*Trim.free T (reset x) +
      2*(ENNReal.ofReal (q x.1) * ENNReal.ofReal T) := by
  have h := Trim.distance T (reset x) (fun _ => -x.1)
  have he (u : ℝ) : signal u (reset x) - -x.1 = signal u x := by
    simp [signal,reset,add_comm]
  have hq : q (-x.1) = q x.1 := by simp [q]
  simpa only [Trim.free,Probe.spent,he,hq,lintegral_const,Measure.restrict_apply_univ,
    Real.volume_Ioc,sub_zero] using h

theorem finite_prior (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) :
    (∫⁻ x, ENNReal.ofReal (q x.1) ∂model W b y) ≠ ∞ := by
  have H : Integrable (fun x : Space => q x.1) (model W b y) := by
    have he : rate (fun _ => 0) 0 = fun x => q x.1 := by
      funext x
      simp [rate,signal,DriverPath.start,scaleCoord,q]
    rw [←he]
    exact (rate_mom hw b y (fun _ => 0) 0).int
  rw [←ofReal_integral_eq_lintegral_ofReal H (ae_of_all _ fun _ => q_nonneg _)]
  exact ENNReal.ofReal_ne_top

theorem general_base (ρ : Measure S) [IsProbabilityMeasure ρ] (P : Measure Γ)
    [IsProbabilityMeasure P] (hw : IsBrownianReal coord W) (ht : 0 ≤ T)
    (hp : (∫⁻ x, ENNReal.ofReal (q x.1) ∂source p W) ≠ ∞) :
    (∫⁻ x, Trim.baseline T x ∂trialLaw (source p W) ρ P) ≠ ∞ := by
  unfold Trim.baseline
  rw [←lintegral_map (Trim.free_meas T) measurable_fst,trialLaw,Measure.map_fst_prod,
    measure_univ,one_smul]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (majorize T))
  refine Trim.finite_double ((Trim.free_meas T).comp reset_meas) ?_ ?_
  · rw [←lintegral_map (Trim.free_meas T) reset_meas,reset_law]
    exact (signal_cost hw ht).trans_ne ENNReal.ofReal_ne_top
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top hp ENNReal.ofReal_ne_top

theorem finite_base (ρ : Measure S) [IsProbabilityMeasure ρ] (P : Measure Γ)
    [IsProbabilityMeasure P] (hw : IsBrownianReal coord W) (b : ℝ) (y : Plane) (ht : 0 ≤ T) :
    (∫⁻ x, Trim.baseline T x ∂trialLaw (model W b y) ρ P) ≠ ∞ := by
  exact general_base ρ P hw ht (finite_prior hw b y)

end CountingBounds.Arrival
end

/-!
# Mixing the initial position without conditioning on a chosen point mass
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

section
variable {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [SFinite ν]

theorem mix_eq (W : Measure DriverPath) [IsProbabilityMeasure W] (p : Measure Plane)
    {G : Space × Ξ → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ x, G x ∂(source p W).prod ν) =
    ∫⁻ y, ∫⁻ x, G x ∂(source (Measure.dirac y) W).prod ν ∂p := by
  have hξ := hg.lintegral_prod_right' (ν := ν)
  rw [lintegral_prod _ hg.aemeasurable,lintegral_prod _ hξ.aemeasurable]
  exact lintegral_congr fun y => by
    rw [lintegral_prod _ hg.aemeasurable,lintegral_prod _ hξ.aemeasurable,lintegral_dirac]

theorem full (W : Measure DriverPath) [IsProbabilityMeasure W] (p : Measure Plane)
    {R : Space × Ξ → Prop} (hr : ∀ᵐ x ∂(source p W).prod ν, R x) :
    ∀ᵐ y ∂p, ∀ᵐ x ∂(source (Measure.dirac y) W).prod ν, R x := by
  obtain ⟨B,hB,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hr)
  let F := B.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator hm
  have hu : (∫⁻ x, F x ∂(source p W).prod ν) = 0 := by
    rw [show F = B.indicator (fun _ => (1:ℝ≥0∞)) from rfl,lintegral_indicator_const hm,h0,mul_zero]
  have hl := hf.lintegral_prod_right' (ν := ν)
  have h := (lintegral_eq_zero_iff (hl.lintegral_prod_right' (ν := W.prod W))).mp
    ((lintegral_prod _ hl.aemeasurable).symm.trans
      ((lintegral_prod _ hf.aemeasurable).symm.trans hu))
  filter_upwards [h] with y hy
  apply ae_iff.mpr
  apply measure_mono_null hB
  have he : (∫⁻ x, F x ∂(source (Measure.dirac y) W).prod ν) = 0 := by
    rw [lintegral_prod _ hf.aemeasurable,lintegral_prod _ hl.aemeasurable,lintegral_dirac]
    exact hy
  simpa only [F,lintegral_indicator_const hm,one_mul] using he

end

end CountingBounds.Arrival
end

/-!
# Testing the actual prefix law starting at any independent prior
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

theorem covered (μ : Measure Space) (ρ : Measure S) (hn : Raw P N) (t : ℝ) :
    ∀ᵐ x ∂trialLaw μ ρ P, Solve.Recover t (N x.2.2) :=
  Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (hn.lift t))

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] in
theorem shorter (hn : Raw P N) (hu : u ≤ T) (h : allowed (trialLaw μ ρ P) N T A Y) :
    ∃ Z, allowed (trialLaw μ ρ P) N u A Z ∧ ∀ᵐ x ∂trialLaw μ ρ P, Through (Y x) (Z x) u := by
  obtain ⟨Z,hz,hs⟩ := Solve.resolve μ ρ u hn h.1
  have hh : ∀ᵐ x ∂trialLaw μ ρ P, Solve.realizable N u A x (Z x) ∧
      Through (Y x) (Z x) u ∧ ((Z x).1 : ℝ≥0∞) ≤ (Y x).1 := by
    filter_upwards [h.2.2.1,hs,covered μ ρ hn T] with x hx h0 h1
    obtain ⟨v,hf,hg⟩ := Trim.restrict_one h.1 hu h1 hx
    rw [h0.1 _ hf]
    exact ⟨hf,hg⟩
  exact ⟨Z,⟨h.1,hz,hh.mono fun _ a => a.1,ne_top_of_le_ne_top h.2.2.2
    (lintegral_mono_ae (hh.mono fun _ a => a.2.2))⟩,hh.mono fun _ a => a.2.1⟩

def loop (hw : IsBrownianReal coord W) (hn : Raw P N)
    (h : allowed (trialLaw (source p W) ρ P) N t A Y) :
    Loop (planar hw p) (Canonical.policy A h.1) ρ P N t where
  times := Y
  read := h.2.1
  solve := by
    let B := planar hw p
    let a := Canonical.policy A h.1
    filter_upwards [h.2.2.1,covered (source p W) ρ hn t] with x hx hr
    exact Solve.lift_solution hr (gate_strip t (B.intensity a x.1 x.2.1))
      (gate_borel t (B.intensity_meas a _ _)) hx

theorem score_with_prior (hw : IsBrownianReal coord W) (ht : 0 ≤ t)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) (hb : Link.capped A)
    (d : S × Record) (x : Space) :
    (planar hw p).like (Canonical.policy A ha) t (d,x) =
      Polar.score t d.2 (A d) x := by
  let a := Canonical.policy A ha
  let B := planar hw p
  have he : Energy (a.cmd d) 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (Link.all_good ha hb d t).2
  exact (congrFun (B.like_eq a ht d he) x).trans (by
    unfold Brownian.likelihood
    rw [intervalIntegral.integral_of_le ht];rfl)

theorem observe (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 ≤ t)
    (h : allowed (trialLaw (source p W) ρ P) N t A Y) (hb : Link.capped A)
    {F : (S × Record) × Space → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F ((x.2.1,Y x),x.1) ∂trialLaw (source p W) ρ P) =
      ∫⁻ d, ∫⁻ w, F (d,w) * ENNReal.ofReal (Records.weight (A d) d.2 t w)
        ∂source p W ∂ρ.prod (reference t) := by
  refine (Link.tests (loop hw hn h) hn hf).trans ?_
  exact lintegral_congr fun d => lintegral_congr fun x =>
    congrArg (F (d,x) * ·) ((score_with_prior (p := p) hw ht h.1 hb d x).trans
      (score_real (A d) d.2 t x))

end CountingBounds.Arrival
end

/-!
# A finite total jump charge suffices for safe cancellation in extended reals
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {M L B V J : Ω → ℝ≥0∞} {a c H : ℝ≥0∞}

theorem sum_balance (hm : Measurable M) (hl : Measurable L) (hv : Measurable V)
    (h : ∀ᵐ x ∂ν, a*M x+B x ≤ c*L x+V x+J x)
    (hj : (∫⁻ x, J x ∂ν) ≤ ∫⁻ x, B x ∂ν)
    (hb : ∀ x, J x ≤ H*L x) (hh : H ≠ ∞) (hi : (∫⁻ x, L x ∂ν) ≠ ∞) :
    a*(∫⁻ x, M x ∂ν) ≤ c*(∫⁻ x, L x ∂ν) + ∫⁻ x, V x ∂ν := by
  have hJ : (∫⁻ x, J x ∂ν) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (lintegral_mono hb)
    rw [lintegral_const_mul H hl]
    exact ENNReal.mul_ne_top hh hi
  have h₀ := lintegral_mono_ae h
  have h₁ : Measurable (fun x => a * M x) := measurable_const.mul hm
  have h₂ : Measurable (fun x => c * L x) := measurable_const.mul hl
  have h₃ : Measurable (fun x => c * L x + V x) := h₂.add hv
  rw [lintegral_add_left h₁,lintegral_add_left h₃,lintegral_add_left h₂,
    lintegral_const_mul _ hm,lintegral_const_mul _ hl] at h₀
  exact ENNReal.le_of_add_le_add_right hJ ((add_le_add le_rfl hj).trans h₀)

end CountingBounds.Arrival
end

/-!
# Mass and loss of the prefixes are the actual probability and expected rate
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

theorem normalized (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 ≤ t)
    (h : allowed (trialLaw (model W b y) ρ P) N t A Y) (hb : Link.capped A) :
    (∫⁻ d, stocks (model W b y) A d t ∂ρ.prod (reference t)) = 1 := by
  have H := observe hw hn ht h hb (F := fun _ => 1) measurable_const
  simp only [one_mul,lintegral_const,measure_univ,mul_one] at H
  refine Eq.trans ?_ H.symm
  apply lintegral_congr
  intro d
  exact ofReal_integral_eq_lintegral_ofReal (weight_mom hw b y (obey h.1 hb d).1 d.2 t).int
    (ae_of_all _ (weight_pos _ _ _))

def rateTest (A : S × Record → ℝ → Plane) (t : ℝ) (z : (S × Record) × Space) :=
  ENNReal.ofReal (rate (A z.1) t z.2)

theorem rateTest_meas (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) (t : ℝ) :
    Measurable (rateTest A t) :=
  (measurable_q.comp (((Cluster.read_signal t).comp measurable_snd).sub
    ((ha.mono Canonical.predictable_le le_rfl).comp (measurable_fst.prodMk measurable_const)))).ennreal_ofReal

theorem actual (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 ≤ t)
    (h : allowed (trialLaw (model W b y) ρ P) N t A Y) (hb : Link.capped A) :
    (∫⁻ d, losses (model W b y) A d t ∂ρ.prod (reference t)) =
      ∫⁻ x, Link.observed Link.loss A Y x t ∂trialLaw (model W b y) ρ P := by
  refine Eq.trans ?_ (observe hw hn ht h hb (rateTest_meas h.1 t)).symm
  apply lintegral_congr
  intro d
  refine (ofReal_integral_eq_lintegral_ofReal (due_int hw b y (obey h.1 hb d).1 d.2 t)
    (ae_of_all _ (due_pos _ _ _))).trans ?_
  apply lintegral_congr
  intro x
  rw [rateTest,due,update,ENNReal.ofReal_mul (weight_pos _ _ _ _),mul_comm]

theorem actual_earlier (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 ≤ t) (hu : t ≤ T)
    (h : allowed (trialLaw (model W b y) ρ P) N T A Y) (hb : Link.capped A) :
    (∫⁻ d, losses (model W b y) A d t ∂ρ.prod (reference t)) =
      ∫⁻ x, Link.observed Link.loss A Y x t ∂trialLaw (model W b y) ρ P := by
  obtain ⟨Z,hz,he⟩ := shorter hn hu h
  rw [actual hw hn ht hz hb]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  have he' := Canonical.strict_past h.1 x.2.1 (Y x) (Z x) t (fun u hu => hx u hu.le)
  simp only [Link.observed,Link.loss,Link.output,he']

end CountingBounds.Arrival
end

/-!
# Sum over the actual ordered-time reference and discard the opening reserve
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
    {μ : Measure Space} [SFinite μ] {s e b : ℝ} {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}

theorem terminal_meas {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ≥0∞}
    (h : Measurable (Function.uncurry F)) (T : ℝ) : Measurable (fun d => F d T) :=
  h.comp (measurable_prodMk_right (y := T))

theorem aggregate (hw : IsBrownianReal coord W) (ρ : Measure S) [IsProbabilityMeasure ρ]
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) (hb : Link.capped A)
    (hD : 0 ≤ D) (hT : D ≤ T) (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e)
    (hf : Family f k l) (h : ∀ u ∈ Icc D T, Certified (model W b y) s e k l u)
    (hi : (∫⁻ d, roll D T (losses (model W b y) A) d ∂ρ.prod (reference T)) ≠ ∞) :
    let ν := model W b y
    let m := ρ.prod (reference T)
    pace s * (∫⁻ d, roll D T (stocks ν A) d ∂m) ≤
      factor s e * (∫⁻ d, roll D T (losses ν A) d ∂m) +
        capital e * (∫⁻ d, stocks ν A d T ∂m) := by
  let ν := model W b y
  have hv := terminal_meas (values_meas ν s hf.cont.1 ha) T
  dsimp only
  refine le_trans (sum_balance (a := pace s) (c := factor s e) (ν := ρ.prod (reference T))
    (roll_meas D T (stocks_meas ν ha))
    (roll_meas D T (losses_meas ν ha)) hv ?_ (cancel ν ρ s hf.cont.1 ha hD T)
      (small T ha hb h) ENNReal.ofReal_ne_top hi) (add_le_add le_rfl ?_)
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (reference_good T)] with d hd
    exact record_balance hw b y (obey ha hb d) (hD.trans (le_begin d.2 D))
      (begin_le hD hT hd) (past_begin hd D) hs hu he hf
      (fun u hu => h u ⟨(le_begin d.2 D).trans hu.1,hu.2⟩)
  rw [←lintegral_const_mul' _ _ (show capital e ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact lintegral_mono fun d => price_le (h T ⟨hT,le_rfl⟩) (obey ha hb d) _

end CountingBounds.Arrival
end

/-!
# Time integrals under the actual law and the total expected number of clicks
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

theorem duration (hw : IsBrownianReal coord W) (hn : Raw P N) (hD : 0 ≤ D)
    (h : allowed (trialLaw (model W b y) ρ P) N T A Y) (hb : Link.capped A) :
    (∫⁻ d, roll D T (stocks (model W b y) A) d ∂ρ.prod (reference T)) =
      ENNReal.ofReal (T-D) := by
  rw [timeline ρ hD T (stocks_meas _ h.1)]
  have H : (∫⁻ _ in Ioc D T, (1 : ℝ≥0∞)) = ENNReal.ofReal (T-D) := by
    simp [Real.volume_Ioc]
  refine Eq.trans ?_ H
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨_,hg,_⟩ := shorter hn ht.2 h
  exact normalized hw hn (hD.trans ht.1.le) hg hb

theorem expense (hw : IsBrownianReal coord W) (hn : Raw P N) (hD : 0 ≤ D)
    (h : allowed (trialLaw (model W b y) ρ P) N T A Y) (hb : Link.capped A) :
    (∫⁻ d, roll D T (losses (model W b y) A) d ∂ρ.prod (reference T)) ≤
      cost (trialLaw (model W b y) ρ P) Y := by
  rw [timeline ρ hD T (losses_meas _ h.1),←Trim.total_cost hn h]
  let ν := trialLaw (model W b y) ρ P
  have he : (∫⁻ x, Probe.charge T A Y x ∂ν) =
      ∫⁻ t in Ioc 0 T, ∫⁻ x, Link.observed Link.loss A Y x t ∂ν :=
    lintegral_lintegral_swap (f := Link.observed Link.loss A Y)
      ((show Measurable _ from Link.loss_joint h.1 h.2.1).aemeasurable)
  rw [he]
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc hD le_rfl))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (actual_earlier hw hn (hD.trans ht.1.le) ht.2 h hb).le

end CountingBounds.Arrival
end

/-!
# The finite-window inequality with bounded control from raw Brownian and Poisson data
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

theorem bounded (hw : IsBrownianReal coord W) (hn : Raw P N) (hD : 0 ≤ D)
    (hT : D ≤ T) (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e) (hf : Family f k l)
    (hc : ∀ u ∈ Icc D T, Certified (model W b y) s e k l u)
    (h : allowed (trialLaw (model W b y) ρ P) N T A Y) (hb : Link.capped A) :
    pace s * ENNReal.ofReal (T-D) ≤
      factor s e * cost (trialLaw (model W b y) ρ P) Y + capital e := by
  have hl := expense hw hn hD h hb
  have hi := ne_top_of_le_ne_top h.2.2.2 hl
  have H := aggregate hw ρ h.1 hb hD hT hs hu he hf hc hi
  dsimp only at H
  rw [duration hw hn hD h hb,normalized hw hn (hD.trans hT) h hb,mul_one] at H
  exact H.trans (add_le_add (mul_le_mul_right hl _) le_rfl)

end CountingBounds.Arrival
end

/-!
# Uniform lower invoice carried from bounded rules to all finite expected counts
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

def invoice (s e D T : ℝ) := (pace s * ENNReal.ofReal (T-D) - capital e) / factor s e

theorem positive_factor (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e) :
    0 < 1+defect e (1/s^2) := by
  have h : 1 ≤ 1/s^2 := (le_div_iff₀ (sq_pos_of_pos hs)).mpr
    (by rw [one_mul];exact pow_le_one₀ hs.le hu)
  unfold defect
  linarith

theorem read_invoice (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e) {n : ℝ≥0∞} :
    invoice s e D T ≤ n ↔ pace s * ENNReal.ofReal (T-D) ≤ factor s e * n + capital e := by
  have hp : 0 < factor s e := ENNReal.ofReal_pos.mpr (positive_factor hs hu he)
  rw [invoice,ENNReal.div_le_iff' hp.ne' ENNReal.ofReal_ne_top,tsub_le_iff_right]

theorem all_cost (hw : IsBrownianReal coord W) (hn : Raw P N) (hD : 0 ≤ D)
    (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e) (hf : Family f k l)
    (hc : ∀ u ∈ Icc D T, Certified (model W b y) s e k l u)
    (h : allowed (trialLaw (model W b y) ρ P) N T A Y) :
    invoice s e D T ≤ cost (trialLaw (model W b y) ρ P) Y := by
  rcases le_total T D with hT|hT
  · simp [invoice,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hT)]
  apply Trim.lift_bound hn (finite_base ρ P hw b y (hD.trans hT)) _ h
  intro B Z hz hb
  exact (read_invoice hs hu he).mpr (bounded hw hn hD hT hs hu he hf hc hz hb)

theorem real_bound (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e) {n : ℝ≥0∞} (hi : n ≠ ∞)
    (h : invoice s e D T ≤ n) :
    4*s/3 * (T-D) ≤ (1+defect e (1/s^2)) * n.toReal + (1551/1000+e)/2 := by
  have hp := positive_factor hs hu he
  have hb := (read_invoice hs hu he).mp h
  unfold pace Records.factor capital at hb
  have he' := ENNReal.toReal_mono (by finiteness) hb
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ 4*s/3 by positivity),ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (1551/1000+e)/2)] at he'
  have hv : T-D ≤ (ENNReal.ofReal (T-D)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp le_rfl
  exact le_trans (mul_le_mul_of_nonneg_left hv (by positivity)) he'

end CountingBounds.Arrival
end
