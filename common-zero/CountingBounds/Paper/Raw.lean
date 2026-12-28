module

public import CountingBounds.Paper.Uncapped
public import CountingBounds.Summation.Expected

@[expose] public section

/-!
# The ledger uses the true likelihood at every time

An infinite command energy before the given time sets the whole record
weight to zero. No global cap or extension to a later time is needed.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Hidden Hidden.Drivers ProbabilityTheory PairTest Records
open scoped ENNReal Classical

def rawClick (a : ℝ → Plane) (r : Record) (t : ℝ) := update a t (rawWeight a r t)

def rawMass (μ : Measure Space) (a : ℝ → Plane) (r : Record) (t : ℝ) :=
  ENNReal.ofReal (amount μ (rawWeight a r t))

def rawLoss (μ : Measure Space) (a : ℝ → Plane) (r : Record) (t : ℝ) :=
  ENNReal.ofReal (amount μ (rawClick a r t))

variable {S : Type*} [MeasurableSpace S]

def rawTable (i : ℝ) (μ : Measure Space) (B : S × Record → ℝ → Plane)
    (d : S × Record) (t : ℝ) := stake i μ (rawWeight (B d) d.2 t) t

def rawStocks (μ : Measure Space) (B : S × Record → ℝ → Plane) (d : S × Record) :=
  rawMass μ (B d) d.2

def rawLosses (μ : Measure Space) (B : S × Record → ℝ → Plane) (d : S × Record) :=
  rawLoss μ (B d) d.2

theorem rawClick_pos (a : ℝ → Plane) (r : Record) (t : ℝ) (ω : Space) :
    0 ≤ rawClick a r t ω := mul_nonneg (rawWeight_pos _ _ _ _) (rate_pos _ _ _)

variable {W : Measure DriverPath} [IsProbabilityMeasure W] {a : ℝ → Plane}

theorem rawWeight_int (hw : IsBrownianReal coord W) (i : ℝ) (y : Plane)
    (ha : Measurable a) (r : Record) (t : ℝ) :
    Integrable (rawWeight a r t) (model W i y) := by
  rw [rawWeight_eq ha]
  split
  · exact (weight_mom hw i y ha r t).int
  · simp

theorem rawClick_int (hw : IsBrownianReal coord W) (i : ℝ) (y : Plane)
    (ha : Measurable a) (r : Record) (t : ℝ) :
    Integrable (rawClick a r t) (model W i y) := by
  rw [rawClick, rawWeight_eq ha]
  split
  · exact due_int hw i y ha r t
  · rw [show update a t 0 = 0 by funext ω; simp [update]]
    simp

end CountingBounds.Paper
end

/-!
# Joint measurability and arrival updates for uncapped commands

The accumulated rate is a nonnegative integral with a variable upper
endpoint. Keeping that integral in ℝ≥0∞ also covers paths with zero
survival probability.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Set Hidden Hidden.Drivers ProbabilityTheory PairTest Records Arrival
open scoped ENNReal Classical

theorem read_rawWeight {Ω : Type*} [MeasurableSpace Ω] {A : Ω → ℝ → Plane}
    {R : Ω → Record} {U : Ω → ℝ} {X : Ω → Space}
    (hA : Measurable (Function.uncurry A)) (hr : Measurable R)
    (hu : Measurable U) (hx : Measurable X) :
    Measurable (fun p => rawWeight (A p) (R p) (U p) (X p)) := by
  let F := fun p u => rate (A p) u (X p)
  have hm : Measurable (Function.uncurry F) :=
    measurable_q.comp ((Compensation.signal_meas.comp
      (measurable_snd.prodMk (hx.comp measurable_fst))).sub hA)
  let G := fun p => (Ioc 0 (U p)).indicator (fun u => ENNReal.ofReal (F p u))
  have hg : Measurable (Function.uncurry G) := hm.ennreal_ofReal.indicator
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hu.comp measurable_fst)))
  have hi : Measurable (fun p => ∫⁻ u in Ioc 0 (U p), ENNReal.ofReal (F p u)) := by
    simp_rw [← lintegral_indicator measurableSet_Ioc]
    exact hg.lintegral_prod_right'
  have hp : Measurable (fun p => ∏ i, ENNReal.ofReal (F p ((R p).2 i))) := by
    have he (p : Ω) : ENNReal.ofReal (∏ i, F p ((R p).2 i)) =
        ∏ i, ENNReal.ofReal (F p ((R p).2 i)) :=
      ENNReal.ofReal_prod_of_nonneg fun _ _ => rate_pos _ _ _
    simp_rw [← he]
    exact (over_record hm hr).ennreal_ofReal
  exact ((Points.measurable_silence.comp hi).mul hp).ennreal_toReal

variable {a : ℝ → Plane}

theorem rawWeight_time (ha : Measurable a) (r : Record) :
    Measurable (Function.uncurry (rawWeight a r)) :=
  read_rawWeight (A := fun _ => a) (ha.comp measurable_snd) measurable_const
    measurable_fst measurable_snd

theorem rawClick_time (ha : Measurable a) (r : Record) :
    Measurable (Function.uncurry (rawClick a r)) :=
  (rawWeight_time ha r).mul (time_rate ha)

theorem raw_amount_meas (μ : Measure Space) [SFinite μ] (ha : Measurable a) (r : Record) :
    Measurable (fun t => amount μ (rawWeight a r t)) :=
  read_amount μ (rawWeight_time ha r)

theorem raw_click_amount_meas (μ : Measure Space) [SFinite μ] (ha : Measurable a) (r : Record) :
    Measurable (fun t => amount μ (rawClick a r t)) :=
  read_amount μ (rawClick_time ha r)

variable {S : Type*} [MeasurableSpace S] {B : S × Record → ℝ → Plane}

theorem rawAccount_meas (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) :
    Measurable (Function.uncurry (fun p : Entry S => rawWeight (B p.1) p.1.2 p.2)) :=
  read_rawWeight (Arrival.input ha) measurable_fst.fst.snd measurable_fst.snd measurable_snd

theorem rawStocks_meas (μ : Measure Space) [SFinite μ]
    (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) :
    Measurable (Function.uncurry (rawStocks μ B)) :=
  (read_amount μ (rawAccount_meas ha)).ennreal_ofReal

theorem rawLosses_meas (μ : Measure Space) [SFinite μ]
    (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) :
    Measurable (Function.uncurry (rawLosses μ B)) := by
  have hm : Measurable (Function.uncurry (fun p : Entry S => rawClick (B p.1) p.1.2 p.2)) :=
    (rawAccount_meas ha).mul (read_rate (Arrival.input ha) measurable_fst.snd measurable_snd)
  exact (read_amount μ hm).ennreal_ofReal

theorem rawTable_meas {W : Measure DriverPath} [IsProbabilityMeasure W]
    (hw : IsBrownianReal coord W) {i : ℝ} (hi : i = 0 ∨ i = 1)
    (y : Plane) (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) :
    Measurable (Function.uncurry (rawTable i (model W i y) B)) :=
  stake_meas hw hi y measurable_snd (rawAccount_meas ha) fun p =>
    rawWeight_int hw i y ((Canonical.policy B ha).section p.1) p.1.2 p.2

theorem raw_mark (a : ℝ → Plane) (r : Record) (t : ℝ) :
    rawWeight a (put r t) t = rawClick a r t := by
  funext x
  have he : (∏ i, ENNReal.ofReal (rate a ((put r t).2 i) x)) =
      (∏ i, ENNReal.ofReal (rate a (r.2 i) x)) * ENNReal.ofReal (rate a t x) := by
    change (∏ i : Fin (r.1+1), ENNReal.ofReal (rate a
      (Fin.snoc (α := fun _ => ℝ) r.2 t i) x)) = _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
  simp only [rawClick, update, rawWeight, Points.weight, Points.total, he, ← mul_assoc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (rate_pos _ _ _)]

theorem raw_same_weight {r : Record} {t : ℝ}
    (ha : Measurable[Canonical.predictable S] (Function.uncurry B))
    (z : S) (hr : ∀ i, r.2 i ≤ t) :
    rawWeight (B (z,put r t)) (put r t) t = rawClick (B (z,r)) r t := by
  rw [raw_mark]
  funext x
  have he : Points.total t (fun _ u => rate (B (z,put r t)) u x) r =
      Points.total t (fun _ u => rate (B (z,r)) u x) r :=
    lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu =>
      congrArg ENNReal.ofReal (same_rate ha z r hu.2 x))
  simp only [rawClick, update, rawWeight, Points.weight, he, same_rate ha z r (le_refl t)]
  congr 3
  exact Finset.prod_congr rfl fun i _ => congrArg ENNReal.ofReal (same_rate ha z r (hr i) x)

end CountingBounds.Paper
end

/-!
# Physical estimates for measurable commands

The true record weight satisfies the polynomial tests at the physical
width itself. At zero width the mass bounds follow from nonnegativity.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Real ProbabilityTheory Hidden Hidden.Drivers Records PairTest
open scoped ENNReal

variable {W : Measure DriverPath} [IsProbabilityMeasure W] {i t : ℝ} {a : ℝ → Plane}

theorem raw_height_fin (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (ht : 0 ≤ t) (hv : 0 < v i t) (ha : Measurable a) (y : Plane) (r : Record) :
    height (model W i y) (rawWeight a r t) t ≠ ∞ :=
  finite_height hv (raw_tests hw hi ht hv ha y 0 r)

theorem raw_cap (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (ht : 0 ≤ t) (ha : Measurable a) (y : Plane) (r : Record) :
    √(v i t) * level (model W i y) (rawWeight a r t) t ≤
      amount (model W i y) (rawWeight a r t) := by
  rcases (v_nonneg i ht).eq_or_lt with hv | hv
  · rw [← hv, sqrt_zero, zero_mul]
    exact integral_nonneg (rawWeight_pos _ _ _)
  exact physical_cap hv (raw_tests hw hi ht hv ha y 0 r)

theorem raw_step (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (ht : 0 < t) (ha : Measurable a) (y : Plane) (r : Record) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    let ν := model W i y
    v i t * √(v i t) * level ν (rawClick a r t) t + A z * (v i t) ^ 2 * amount ν (rawWeight a r t) ≤
      v i t * (v i t * √(v i t) * level ν (rawWeight a r t) t) +
        D z * v i t * amount ν (rawClick a r t) := by
  have hv := v_pos (i := i) ht.le (.inl ht)
  exact physical_step (a := a) hv (raw_tests hw hi ht.le hv ha y (a t) r) hz hz1

theorem raw_rate_floor (hw : IsBrownianReal coord W) (hi : i = 0 ∨ i = 1)
    (ht : 0 ≤ t) (ha : Measurable a) (y : Plane) (r : Record) :
    v i t * amount (model W i y) (rawWeight a r t) ≤ amount (model W i y) (rawClick a r t) := by
  rcases (v_nonneg i ht).eq_or_lt with hv | hv
  · rw [← hv, zero_mul]
    exact integral_nonneg (rawClick_pos _ _ _)
  have h : amount (model W i y) (rawWeight a r t) ≤
      energy (model W i y) (rawWeight a r t) (endpoint (v i t) (a t) t) :=
    lift_mass_le (raw_tests hw hi ht hv ha y (a t) r)
  rw [Records.energy_eq hv] at h
  exact (mul_comm (v i t) _).trans_le ((le_div_iff₀ hv).mp h)

end CountingBounds.Paper
end

/-!
# Integrating the true likelihood against the ordered record law

The constant test gives the mass of a prefix. Testing the rate itself
is valid for nonnegative integrals, even at times of infinite mean rate.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Records
open Early Arrival
open Trim (trialLaw)
open scoped ENNReal

variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {t T b : ℝ} {y : Plane} {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record}

/-- A measurable solution of (1). There is no cost assumption. -/
def counted (M : Measure (Space × S × Γ)) (N : Γ → Measure Plane) (t : ℝ)
    (A : S × Record → ℝ → Plane) (Y : Space × S × Γ → Record) :=
  Measurable[Canonical.predictable S] (Function.uncurry A) ∧ Measurable Y ∧
  ∀ᵐ x ∂M, Solve.realizable N t A x (Y x)

theorem counted_of_allowed {M : Measure (Space × S × Γ)} (h : allowed M N t A Y) :
    counted M N t A Y :=
  ⟨h.1,h.2.1,h.2.2.1⟩

omit [IsProbabilityMeasure ρ] in
theorem prefix_counted {μ : Measure Space} (hn : Raw P N) (ht : t ≤ T)
    (h : counted (trialLaw μ ρ P) N T A Y) :
    ∃ Z, counted (trialLaw μ ρ P) N t A Z ∧ ∀ᵐ x ∂trialLaw μ ρ P, Compensation.Through (Y x) (Z x) t := by
  obtain ⟨Z,hz,hs⟩ := Solve.resolve μ ρ t hn h.1
  have he : ∀ᵐ x ∂trialLaw μ ρ P,
      Solve.realizable N t A x (Z x) ∧ Compensation.Through (Y x) (Z x) t := by
    filter_upwards [h.2.2,hs,covered μ ρ hn T] with x hx hr hc
    obtain ⟨z,hz',he',_⟩ := Trim.restrict_one h.1 ht hc hx
    rw [hr.1 z hz']
    exact ⟨hz',he'⟩
  exact ⟨Z,⟨h.1,hz,he.mono fun _ e => e.1⟩,he.mono fun _ e => e.2⟩

def physicalLoop {p : Measure Plane} [IsProbabilityMeasure p]
    (hw : IsBrownianReal coord W) (hn : Raw P N)
    (h : counted (trialLaw (source p W) ρ P) N t A Y) :
    Loop (planar hw p) (Canonical.policy A h.1) ρ P N t where
  times := Y
  read := h.2.1
  solve := by
    let B := planar hw p
    let a := Canonical.policy A h.1
    filter_upwards [h.2.2,covered (source p W) ρ hn t] with x hx hr
    exact Solve.lift_solution hr (gate_strip t (B.intensity a x.1 x.2.1))
      (gate_borel t (B.intensity_meas a _ _)) hx

theorem raw_observe {p : Measure Plane} [IsProbabilityMeasure p]
    (hw : IsBrownianReal coord W) (hn : Raw P N)
    (h : counted (trialLaw (source p W) ρ P) N t A Y)
    {F : (S × Record) × Space → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F ((x.2.1,Y x),x.1) ∂trialLaw (source p W) ρ P) =
      ∫⁻ d, ∫⁻ w, F (d,w) * ENNReal.ofReal (rawWeight (A d) d.2 t w)
        ∂source p W ∂ρ.prod (reference t) := by
  refine (Link.tests (physicalLoop hw hn h) hn hf).trans ?_
  exact lintegral_congr fun d => lintegral_congr fun x =>
    congrArg (F (d,x) * ·) (rawWeight_ofReal ((Canonical.policy A h.1).section d) d.2 t x).symm

theorem raw_normalized (hw : IsBrownianReal coord W) (hn : Raw P N)
    (h : counted (trialLaw (model W b y) ρ P) N t A Y) :
    (∫⁻ d, rawStocks (model W b y) A d t ∂ρ.prod (reference t)) = 1 := by
  have H := raw_observe hw hn h (F := fun _ => 1) measurable_const
  simp only [one_mul,lintegral_const,measure_univ,mul_one] at H
  refine Eq.trans (lintegral_congr fun d => ?_) H.symm
  exact ofReal_integral_eq_lintegral_ofReal
    (rawWeight_int hw b y ((Canonical.policy A h.1).section d) d.2 t)
    (ae_of_all _ (rawWeight_pos _ _ _))

theorem raw_actual_earlier (hw : IsBrownianReal coord W) (hn : Raw P N) (hu : t ≤ T)
    (h : counted (trialLaw (model W b y) ρ P) N T A Y) :
    (∫⁻ d, rawLosses (model W b y) A d t ∂ρ.prod (reference t)) =
      ∫⁻ x, Link.observed Link.loss A Y x t ∂trialLaw (model W b y) ρ P := by
  obtain ⟨Z,hz,he⟩ := prefix_counted hn hu h
  refine Eq.trans ?_ ((raw_observe hw hn hz (rateTest_meas h.1 t)).symm.trans ?_)
  · apply lintegral_congr
    intro d
    refine (ofReal_integral_eq_lintegral_ofReal
      (rawClick_int hw b y (a := A d) ((Canonical.policy A h.1).section d) d.2 t)
      (ae_of_all _ (rawClick_pos _ _ _))).trans ?_
    apply lintegral_congr
    intro x
    rw [rateTest,rawClick,update,ENNReal.ofReal_mul (rawWeight_pos _ _ _ _),mul_comm]
  · apply lintegral_congr_ae
    filter_upwards [he] with x hx
    have he' := Canonical.strict_past h.1 x.2.1 (Y x) (Z x) t (fun u hu => hx u hu.le)
    simp only [Link.observed,Link.loss,Link.output,rateTest,rate,he']

end CountingBounds.Paper
end
