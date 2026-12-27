module

public import CountingBounds.Startup

@[expose] public section

/-!
# Moving the price from the old scale to the new one costs a telescoping amount
-/

noncomputable section
namespace CountingBounds.Rescale
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T s e b : ℝ} {r : Record} {n : ℕ}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}

open Records PairTest Arrival Direction
variable {S : Type*} [MeasurableSpace S] {ρ : Measure S}
    {μ : Measure Space} [IsProbabilityMeasure μ] {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

theorem gap_decr (n : ℕ) : gap (n+1) ≤ gap n := by
  rw [gap_step]
  linarith [gap_pos n]

theorem s_more (n : ℕ) : scale n ≤ scale (n+1) := by
  have hh := gap_pos (n+1)
  exact one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl (gap_decr n))

theorem margin (n : ℕ) : 1-scale n/scale (n+1) ≤ gap n-gap (n+1) := by
  have hh := gap_pos n
  have hi := gap_pos (n+1)
  have hm := mul_le_mul_of_nonneg_right (gap_decr n) hh.le
  unfold scale
  field_simp
  linarith

theorem Run.transfer (h : Run W y ρ A T) (ht : t ∈ Icc 0 T)
    (hs : 0 < s) (hb : 0 < b) (hbs : b ≤ s) (hx : Cheap W 0 t (1/s))
    (hf : Family f k l) (hc : close e f) (he : 0 ≤ e)
    (hz : bank ρ (model W 0 y) A s k t ≠ ∞) :
    (bank ρ (model W 0 y) A b k t).toReal ≤
      (bank ρ (model W 0 y) A s k t).toReal + (1-b/s+e/2) := by
  let ν := model W 0 y
  let B := 1-b/s+e/2
  have hB : 0 ≤ B := add_nonneg (sub_nonneg.mpr ((div_le_one hs).mpr hbs)) (by positivity)
  have he' : bank ρ ν A b k t ≤ bank ρ ν A s k t + ENNReal.ofReal B := by
    have hm : ENNReal.ofReal B = ∫⁻ d, ENNReal.ofReal B * stocks ν A d t ∂ρ.prod (reference t) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h.unit t ht,mul_one]
    rw [hm,bank,bank,←lintegral_add_left (terminal_meas (values_meas ν s hf.cont.1 h.policy) t)]
    refine lintegral_mono fun d => ?_
    have hq := test h.driver hs le_rfl ht.1 hx (h.obey d) y (A d t) d.2
    have ha := ENNReal.ofReal_le_ofReal (switch hs hb hbs _ hq hf hc)
    have had : 0 ≤ amount (model W 0 y) (Records.weight (A d) d.2 t) := integral_nonneg (weight_pos _ _ _)
    dsimp only [B] at hB
    rwa [ENNReal.ofReal_add (price_bounds hs _ hq hf hc).1
      (mul_nonneg hB had),ENNReal.ofReal_mul hB] at ha
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hz,ENNReal.ofReal_ne_top⟩) he'
  rwa [ENNReal.toReal_add hz ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hB] at hh

end CountingBounds.Rescale
end

/-!
# Discounting the cost coefficient in the two-copy certificate
-/

noncomputable section
namespace CountingBounds.Rescale
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T s e b : ℝ} {r : Record} {n : ℕ}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}

open Records PairTest Arrival Direction
variable {S : Type*} [MeasurableSpace S] {ρ : Measure S}
    {μ : Measure Space} [IsProbabilityMeasure μ] {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

def multiplier (e : ℝ) (n : ℕ) := 1+defect e (1/(scale n)^2)

theorem expand (e : ℝ) (n : ℕ) :
    multiplier e n = 1+2*e+8*gap n+4*(gap n)^2 := by
  rw [multiplier,defect,scale,div_pow,one_pow,one_div_one_div]
  ring

theorem mul_one_le (he : 0 ≤ e) (n : ℕ) : 1 ≤ multiplier e n := by
  rw [expand]
  linarith [gap_pos n,sq_nonneg (gap n)]

theorem mul_pos (he : 0 ≤ e) (n : ℕ) : 0 < multiplier e n := one_pos.trans_le (mul_one_le he n)

theorem mul_le (e : ℝ) (n : ℕ) : multiplier e (n+1) ≤ multiplier e n := by
  rw [expand,expand]
  nlinarith [gap_pos (n+1),gap_decr n]

theorem gap_small (hn : 13 ≤ n) : gap n ≤ 3/100 := by
  refine le_trans (b := gap 13) ?_ (by norm_num [gap])
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
    (by norm_num)

theorem error_amount (he : 0 ≤ e) (hn : 13 ≤ n) :
    4/3 - (4*scale n/3)/multiplier e n ≤ 61/5*gap n+3*e := by
  have ha : 0 ≤ multiplier e n-scale n := sub_nonneg.mpr ((s_le n).trans (mul_one_le he n))
  have hh : 4/3 - (4*scale n/3)/multiplier e n ≤ 4/3*(multiplier e n-scale n) := by
    have hp := mul_pos he n
    field_simp
    nlinarith [mul_nonneg ha (sub_nonneg.mpr (mul_one_le he n))]
  refine hh.trans ?_
  rw [expand]
  nlinarith [gap_small hn,gap_pos n,s_min n]

end CountingBounds.Rescale
end

/-!
# Normalized endpoint charges and the moving-grid transition
-/

noncomputable section
namespace CountingBounds.Rescale
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T s e b : ℝ} {r : Record} {n : ℕ}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}

open Records PairTest Arrival Direction
variable {S : Type*} [MeasurableSpace S] {ρ : Measure S}
    {μ : Measure Space} [IsProbabilityMeasure μ] {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

def worth (ρ : Measure S) (μ : Measure Space) (A : S × Record → ℝ → Plane)
    (e : ℝ) (k : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  (bank ρ μ A (scale n) k t).toReal / multiplier e n

theorem worth_nonneg (ρ : Measure S) (μ : Measure Space) (A : S × Record → ℝ → Plane)
    (he : 0 ≤ e) (k : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ worth ρ μ A e k n t :=
  div_nonneg ENNReal.toReal_nonneg (mul_pos he n).le

structure Tariff (e : ℝ) (k : ℝ → ℝ) : Prop where
  low : 0 ≤ e
  high : e ≤ 1/4
  data : ∃ f l, Family f k l ∧ close e f

theorem Run.cert (h : Run W y ρ A T) (hf : Family f k l) (hc : close e f)
    (he : 0 ≤ e) (he' : e ≤ 1/4) (ht : tick n ≤ t) :
    Certified (model W 0 y) (scale n) e k l t :=
  certified h.driver (s_pos n) (s_le n) le_rfl ((tick_pos n).le.trans ht)
    (budget h.driver _ ht) y hf hc he he'

theorem Run.bound (h : Run W y ρ A T) (hF : Tariff e k) (hd : tick n ≤ t) (ht : t ≤ T) :
    bank ρ (model W 0 y) A (scale n) k t ≤ capital e := by
  obtain ⟨_,_,hf,hc⟩ := hF.data
  exact h.cap ⟨(tick_pos n).le.trans hd,ht⟩ (h.cert hf hc hF.low hF.high hd)

theorem Run.worth_le (h : Run W y ρ A T) (hF : Tariff e k) (hd : tick n ≤ t) (ht : t ≤ T) :
    worth ρ (model W 0 y) A e k n t ≤ (1551/1000+e)/2 := by
  have hm := ENNReal.toReal_mono (show capital e ≠ ∞ from ENNReal.ofReal_ne_top)
    (h.bound hF hd ht)
  have he := hF.low
  rw [capital,ENNReal.toReal_ofReal (by positivity)] at hm
  exact le_trans (div_le_self ENNReal.toReal_nonneg (mul_one_le he n)) hm

theorem Run.next (h : Run W y ρ A T) (hF : Tariff e k) (n : ℕ) (ht : tick (n+1) ≤ T) :
    let V := worth ρ (model W 0 y) A e k
    V n (tick (n+1)) ≤ V (n+1) (tick (n+1)) + (gap n-gap (n+1)+e/2) := by
  obtain ⟨_,_,hf,hc⟩ := hF.data
  have hh := h.transfer ⟨(tick_pos (n+1)).le,ht⟩ (s_pos (n+1)) (s_pos n) (s_more n)
    (budget h.driver _ le_rfl) hf hc hF.low
    (ne_top_of_le_ne_top (show capital e ≠ ∞ from ENNReal.ofReal_ne_top) (h.bound hF le_rfl ht))
  have he := hF.low
  dsimp only [worth]
  refine le_trans (div_le_div_of_nonneg_right
    (hh.trans (add_le_add le_rfl (add_le_add (margin n) le_rfl))) (mul_pos he n).le) ?_
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left ENNReal.toReal_nonneg (mul_pos he _) (mul_le e n))
    (div_le_self (by linarith [gap_decr n]) (mul_one_le he _))

end CountingBounds.Rescale
end

/-!
# A step with its exact endpoints and a summable discrete error
-/

noncomputable section
namespace CountingBounds.Rescale
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T s e b : ℝ} {r : Record} {n : ℕ}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}

open Records PairTest Arrival Direction
variable {S : Type*} [MeasurableSpace S] {ρ : Measure S}
    {μ : Measure Space} [IsProbabilityMeasure μ] {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

theorem adjust {m a b x u v : ℝ} (hm : 0 < m) (h : a*x+u ≤ m*b+v) :
    a/m*x+u/m ≤ b+v/m := by
  field_simp
  linarith

theorem Run.step (h : Run W y ρ A T) (hF : Tariff e k) (hn : 13 ≤ n)
    (hd : tick n ≤ t) (hh : t ≤ tick (n+1)) (ht : t ≤ T) :
    let V := worth ρ (model W 0 y) A e k
    let C := cash ρ (model W 0 y) A
    4/3*(t-tick n) + V n (tick n) ≤ C t-C (tick n) + V n t + 61/50*gap n+3/10*e := by
  obtain ⟨_,_,hf,hc⟩ := hF.data
  have he := hF.low
  have hi := h.real (tick_pos n).le hd ht (s_pos n) (s_le n) he hf
    (fun t ht => h.cert hf hc he hF.high ht.1)
  have hr := adjust (mul_pos he n) hi
  have hx := mul_le_mul_of_nonneg_right (error_amount he hn) (sub_nonneg.mpr hd)
  have h' : t-tick n ≤ 1/10 := by linarith [tick_step n]
  have hg := gap_pos n
  have hy := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 61/5*gap n + 3*e)
  dsimp only [worth]
  linarith only [hr,hx,hy]

theorem Run.chain (h : Run W y ρ A T) (hF : Tariff e k) (n : ℕ) (hn : 13 ≤ n)
    (ht : tick n ≤ T) :
    let V := worth ρ (model W 0 y) A e k
    let C := cash ρ (model W 0 y) A
    4/3*(tick n-tick 13) + C (tick 13) ≤
      C (tick n) + V n (tick n) + 70/9*(gap 13-gap n) + n*e := by
  have he := hF.low
  induction n, hn using Nat.le_induction with
  | base =>
    dsimp only
    push_cast
    linarith [worth_nonneg ρ (model W 0 y) A he k 13 (tick 13)]
  | succ n hn ih =>
    have hx := ih ((grid_step n).trans ht)
    have hy := h.step hF hn (grid_step n) le_rfl ht
    have hz := h.next hF n ht
    dsimp only at hx hy hz ⊢
    rw [Nat.cast_succ]
    linarith only [hx,hy,hz,gap_step n,he]

end CountingBounds.Rescale
end

/-!
# Removing the tariff approximation at a fixed horizon
-/

noncomputable section
namespace CountingBounds.Rescale
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T s e b : ℝ} {r : Record} {n : ℕ}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}

open Records PairTest Arrival Direction
variable {S : Type*} [MeasurableSpace S] {ρ : Measure S}
    {μ : Measure Space} [IsProbabilityMeasure μ] {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

theorem locate (ht : tick 13 ≤ T) : ∃ n : ℕ, 13 ≤ n ∧ tick n ≤ T ∧ T ≤ tick (n+1) := by
  let n := ⌊10*(T-1)⌋₊
  norm_num [tick] at ht
  have hh : 0 ≤ 10*(T-1) := by linarith
  have lo : (n:ℝ) ≤ 10*(T-1) := Nat.floor_le hh
  have hi : 10*(T-1) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hl : (13:ℝ) ≤ n := by
    have hh' : (13:ℕ) ≤ n := Nat.le_floor (by push_cast;linarith)
    exact_mod_cast hh'
  refine ⟨n,by exact_mod_cast hl,?_,?_⟩ <;> unfold tick <;> push_cast <;> linarith

theorem total :
    4/3*tick 13 - (5/12 + (tick 13-1) - (5/9)*(1/3-gap 13)) +
      70/9*gap 13 + 1551/2000 ≤ 499/200 := by
  norm_num [tick,gap]

theorem Run.fee_bound (h : Run W y ρ A T) (hn : 13 ≤ n) (hl : tick n ≤ T)
    (hu : T ≤ tick (n+1)) (ht : tick 13 ≤ T) (he : 0 < e) (he' : e ≤ 1/4) :
    4*T/3 ≤ cash ρ (model W 0 y) A T + 499/200 + ((n:ℝ)+1)*e := by
  obtain ⟨_,k,_,hf,hc⟩ := PairTest.choose he
  have hp : Tariff e k := ⟨he.le,he',_,_,hf,hc⟩
  have ha := h.chain hp n hn hl
  have hb := h.step hp hn hl hu le_rfl
  have hm := h.worth_le hp hl le_rfl
  dsimp only at ha hb
  linarith only [ha,hb,hm,h.grids 13 ht,total,gap_pos n,he]

theorem Run.final (h : Run W y ρ A T) :
    4*T/3 ≤ cash ρ (model W 0 y) A T + 499/200 := by
  rcases le_total T 1 with ht|ht
  · have hp : 0 ≤ cash ρ (model W 0 y) A T := ENNReal.toReal_nonneg
    linarith
  rcases le_total T (tick 13) with hl|hl
  · have hx := h.on_grid 0 (by simpa [tick] using ht : tick 0 ≤ T) le_rfl
    norm_num [gap,tick] at hx hl
    linarith [h.first ht]
  obtain ⟨n,hn,hd,hu⟩ := locate hl
  let b := cash ρ (model W 0 y) A T + 499/200
  have hv : Tendsto (fun e : ℝ => b+((n:ℝ)+1)*e) (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous (fun e : ℝ => b+((n:ℝ)+1)*e) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply ge_of_tendsto hv
  filter_upwards [Arrival.fine] with e he
  exact h.fee_bound hn hd hu hl he.1 he.2.1

end CountingBounds.Rescale
end

/-!
# A universal finite-horizon inequality with no moment or intensity envelope on the prior
-/

noncomputable section
namespace CountingBounds.Rescale
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T s e b : ℝ} {r : Record} {n : ℕ}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}

open Records PairTest Arrival Direction
variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {μ : Measure Space} [IsProbabilityMeasure μ] {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

theorem all_priors (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 ≤ T)
    (h : allowed (trialLaw (source p W) ρ P) N T A Y) :
    ENNReal.ofReal (4*T/3-499/200) ≤ cost (trialLaw (source p W) ρ P) Y := by
  apply lift_position h
  intro y hy
  rw [←fixed_start W] at hy ⊢
  apply Trim.lift_bound hn (finite_base ρ P hw 0 y ht) _ hy
  intro B Z hz hb
  obtain ⟨hr,hh⟩ := run hw hn hz hb
  exact le_trans ((ENNReal.ofReal_le_iff_le_toReal hr.finite).mpr
    (sub_le_iff_le_add.mpr hr.final)) hh

/-- The exact physical counts and the error bill obey the same inequality.
A heavy-tailed prior or infinite expected bill is allowed. -/
theorem finite_horizon (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 < T)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) (hy : Measurable Y)
    (hthin : ∀ᵐ x ∂(p.prod (W.prod W)).prod (ρ.prod P), Monotone (Y x).2 ∧
      ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 T ∧
        b.2 ∈ Ioc 0 (q (signal b.1 x.1 - A (x.2.1,Y x) b.1))}).map Prod.fst =
          ∑ i, Measure.dirac ((Y x).2 i)) :
    let μ := (p.prod (W.prod W)).prod (ρ.prod P)
    let M := ∫⁻ x, ((Y x).1 : ℝ≥0∞) ∂μ
    M = (∫⁻ x, ∫⁻ t in Ioc 0 T,
      ENNReal.ofReal (q (signal t x.1 - A (x.2.1,Y x) t)) ∂volume ∂μ) ∧
    ENNReal.ofReal (4*T/3-499/200) ≤ M ∧ ENNReal.ofReal (4*T/3-5/2) ≤ M := by
  have hi : ENNReal.ofReal (4*T/3-499/200) ≤ cost (trialLaw (source p W) ρ P) Y := by
    by_cases hf : cost (trialLaw (source p W) ρ P) Y = ∞
    · exact le_top.trans_eq hf.symm
    exact all_priors hw hn ht.le ⟨ha,hy,hthin,hf⟩
  exact ⟨Compensation.count hn ha hy hthin,hi,(ENNReal.ofReal_le_ofReal (by linarith)).trans hi⟩

end CountingBounds.Rescale
end
