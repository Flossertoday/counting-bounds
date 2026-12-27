module

public import CountingBounds.LongRun

@[expose] public section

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
# A rational precision budget on a tenth-unit grid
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

theorem contract {a : ℝ} (hw : IsBrownianReal coord W) (ha : 0 < a)
    (ht : 0 ≤ t) (h : Cheap W 0 t (1+a)) : Cheap W 0 (t+1/10) (1+a*(41/50)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (50/a)
  have hm' : 0 < (m:ℝ) := (by positivity : 0 < 50/a).trans hm
  let d := (1/200:ℝ)/m
  have hd : 0 < d := by unfold d; positivity
  have he : (m:ℝ)*d = 1/200 := mul_div_cancel₀ _ hm'.ne'
  have hsmall : d ≤ a/10000 := by
    apply (div_le_iff₀ hm').mpr
    linarith [(div_lt_iff₀ ha).mp hm]
  have hh : 201/200 ≤ (1+d)^m := by
    have h₀ := one_add_mul_le_pow (by linarith : -2 ≤ d) m
    linarith
  have hp : (1/(1+d)^2)^(20*m) ≤ (200/201:ℝ)^40 := by
    rw [div_pow,one_pow,←pow_mul,show 2*(20*m) = m*40 by omega,pow_mul,
      show (200/201:ℝ) = 1/(201/200) by norm_num,div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hh _)
  have hq : a*(1/(1+d)^2)^(20*m) ≤ a*(8199/10000) :=
    mul_le_mul_of_nonneg_left (hp.trans (by norm_num)) ha.le
  have hx := (h.mono (show 1+a ≤ 1+d+a by linarith)).many hw le_rfl ht hd.le (20*m)
  rw [show ((↑(20*m):ℝ))*d = 1/10 by push_cast;linarith] at hx
  exact hx.mono (by linarith)

def gap (n : ℕ) := (1/3:ℝ)*(41/50)^n
def tick (n : ℕ) := 1+(n:ℝ)/10
def scale (n : ℕ) := 1/(1+gap n)

theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity
theorem gap_step (n : ℕ) : gap (n+1) = gap n*(41/50) := by unfold gap;rw [pow_succ,mul_assoc]
theorem tick_step (n : ℕ) : tick (n+1) = tick n+1/10 := by unfold tick;push_cast;ring
theorem tick_pos (n : ℕ) : 0 < tick n := by unfold tick;positivity

theorem budget (hw : IsBrownianReal coord W) (n : ℕ) (ht : tick n ≤ t) :
    Cheap W 0 t (1/scale n) := by
  rw [scale,one_div_one_div]
  induction n generalizing t with
  | zero => simpa [gap] using start hw one_pos (by simpa [tick] using ht : 1 ≤ t)
  | succ n ih =>
    rw [tick_step] at ht
    have hx := contract hw (gap_pos n) (show 0 ≤ t-1/10 by linarith [tick_pos n])
      (ih (by linarith))
    rwa [gap_step,←sub_add_cancel t (1/10)]

end CountingBounds.Rescale
end

/-!
# Dilation of a radial price acts by a negative binomial transition on its coefficients
-/

noncomputable section
namespace CountingBounds.Rescale
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T s e b : ℝ} {r : Record} {n : ℕ}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open PairTest TwoCopy
variable {f g : ℕ → ℝ} {k l L : ℝ → ℝ} {v : ℝ}

def prob (v : ℝ) (j i : ℕ) := v^(j+1) * (((i+j).choose j:ℝ) * (1-v)^i)

theorem transition (hv : 0 < v) (hu : v ≤ 1) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) (j : ℕ) :
    HasSum (fun i => prob v j i * z^(i+j))
      (v^(j+1)*z^j / (1-(1-v)*z)^(j+1)) := by
  have hh : ‖(1-v)*z‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu) hz.le)]
    nlinarith
  have ht := (hasSum_choose_mul_geometric_of_norm_lt_one j hh).mul_left (v^(j+1)*z^j)
  convert ht using 1
  · funext i; rw [prob,pow_add,mul_pow]; ring
  · ring

theorem prob_one (hv : 0 < v) (hu : v ≤ 1) (j : ℕ) : HasSum (prob v j) 1 := by
  have ht := transition hv hu one_pos le_rfl j
  simpa [pow_ne_zero _ hv.ne'] using ht

def sends (v : ℝ) (f g : ℕ → ℝ) :=
  ∀ j, HasSum (fun i => prob v j i * f (i+j)) (g j)

theorem transformed (hv : 0 < v) (hu : v ≤ 1) (hf : Family f k l) :
    ∃ g L, Family g (fun x => k (x/v)) L ∧ sends v f g := by
  induction hf with
  | @atom z hz hz' =>
    let y := v*z/(1-(1-v)*z)
    have hd : 0 < 1-(1-v)*z := by nlinarith
    have hy : 0 < y := by unfold y; positivity
    have hf : y ≤ 1 := (div_le_one hd).mpr (by nlinarith)
    have h : 1/y-1 = (1/z-1)/v := by unfold y;field_simp;ring
    have hi : (fun x => basisK z (x/v)) = (fun x => (y/z) * basisK y x) := by
      funext x;rw [basisK,basisK,h]
      rw [show -(1/z-1)*(x/v) = -((1/z-1)/v)*x by ring]
      field_simp
    rw [hi]
    refine ⟨_,_,(Family.atom hy hf).mul (y/z),fun j => ?_⟩
    convert transition hv hu hz hz' j using 1
    dsimp only [y]
    rw [div_pow,mul_pow,pow_succ v,pow_succ (1-(1-v)*z)]
    field_simp
  | add _ _ hF hG =>
    obtain ⟨f',p,hf,hf'⟩ := hF
    obtain ⟨g',q,hg,hg'⟩ := hG
    refine ⟨_,_,hf.add hg,fun j => ?_⟩
    simpa only [mul_add] using (hf' j).add (hg' j)
  | mul c _ hF =>
    obtain ⟨f',p,hf,hf'⟩ := hF
    refine ⟨_,_,hf.mul c,fun j => ?_⟩
    simpa only [mul_left_comm c] using (hf' j).mul_left c

end CountingBounds.Rescale
end

/-!
# The spectral tariff loses at most twice the relative change of scale
-/

noncomputable section
namespace CountingBounds.Rescale
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t T s e b : ℝ} {r : Record} {n : ℕ}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open PairTest TwoCopy
variable {f g : ℕ → ℝ} {k l L : ℝ → ℝ} {v : ℝ}

theorem tail (j : ℕ) (hj : 3 ≤ j) : u (j+1) ≤ u j := by
  by_cases hh : j ≤ 10
  · interval_cases j <;> norm_num [u,TwoCopy.weight]
  rw [u,weight_zero _ (by omega)]
  simpa using u_nonneg j

theorem gain (j i : ℕ) : u (i+j) ≤ u j + 2/((j:ℝ)+1) := by
  by_cases hj : j ≤ 2
  · refine (u_bound _).trans ?_
    interval_cases j <;> norm_num [u,TwoCopy.weight]
  have hh : u (i+j) ≤ u j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add]
      exact (tail _ (by omega)).trans ih
  exact hh.trans (le_add_of_nonneg_right (by positivity))

theorem change (hv : 0 < v) (hu : v ≤ 1) (hc : close e f) (h : sends v f g) (j : ℕ) :
    g j ≤ (f j + (2*(1-v)+e)) := by
  let d := 2/((j:ℝ)+1)
  have hh := ((prob_one hv hu j).mul_right (f j+e+d)).sub
    (hasSum_ite_eq (0:ℕ) (v^(j+1)*d))
  refine (hasSum_le (fun i => ?_) (h j) hh).trans ?_
  · by_cases hi : i = 0
    · subst i
      simp only [prob,Nat.zero_add,Nat.choose_self,Nat.cast_one,pow_zero,mul_one,
        ↓reduceIte]
      have he : 0 ≤ e := by linarith [(hc j).1,(hc j).2]
      linarith [mul_nonneg (by positivity : 0 ≤ v^(j+1)) he]
    rw [ite_eq_right hi,sub_zero]
    have hh' : 0 ≤ prob v j i := by
      have : 0 ≤ 1-v := by linarith
      unfold prob;positivity
    refine mul_le_mul_of_nonneg_left ?_ hh'
    unfold d
    linarith [gain j i,(hc (i+j)).2,(hc j).1]
  have ht := one_add_mul_le_pow (by linarith : -2 ≤ v-1) (j+1)
  rw [show 1+(v-1) = v by ring,Nat.cast_succ] at ht
  unfold d
  field_simp
  linarith

end CountingBounds.Rescale
end

/-!
# Transfer the change of scale to a pair of paths at every record
-/

noncomputable section
namespace CountingBounds.Rescale
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T s e b : ℝ} {r : Record} {n : ℕ}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open PairTest TwoCopy
variable {f g : ℕ → ℝ} {k l L : ℝ → ℝ} {v : ℝ}
open Polar

variable {K : ℝ → ℝ} {B : ℝ}

theorem comparison (hf : Family f k l) (hg : Family g K L) (h : ∀ j, g j ≤ f j+B) :
    PairTest.Good (fun p => price k p+B-price K p) := by
  refine ⟨((price_cont hf.cont.1).add continuous_const).sub (price_cont hg.cont.1),?_,?_⟩
  · intro θ p
    dsimp only
    rw [price_rotate k true θ p,price_rotate K true θ p]
  intro n x
  refine ⟨_,(((mean_price hf n x).add ((mean_mass n x).mul B)).sub (mean_price hg n x)).congr
    (fun p => by ring) rfl,sub_nonneg.mpr ?_⟩
  have hh := fee_le n (coeff n x) (fun j _ => h j)
  simpa only [PairTest.fee,TwoCopy.mass,add_mul,Finset.sum_add_distrib,Finset.mul_sum] using hh

theorem charge_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {w : Ω → ℝ} {x : Ω → ℂ} (ht : Tests μ w x)
    (hf : Family f k l) (hg : Family g K L) (h : ∀ j, g j ≤ f j+B) :
    amount2 μ w x (val K) ≤ amount2 μ w x (val k)+B*(amount μ w)^2 := by
  have hv : guarded (val k) := guarded.value hf.cont.1 hf.safe.1
  have hw : guarded (val K) := guarded.value hg.cont.1 hg.safe.1
  have hh := ht.transfer (comparison hf hg h) ((hv.add (guarded.const _)).sub hw)
  have hi : Mean (μ.prod μ) (joint w x w x (fun p => price k (mix p)+B-price K (mix p)))
      (amount2 μ w x (val k)+B*(amount μ w)^2-amount2 μ w x (val K)) := by
    refine (((ht.1.mean2 hv).add (ht.1.amount_mean.mul B)).sub (ht.1.mean2 hw)).congr
      (fun p => ?_) rfl
    simp only [PairTest.joint,PairTest.val];ring
  rw [amount2,hi.2] at hh
  exact sub_nonneg.mp hh

open Records
variable {μ : Measure Space} [SFinite μ] {w : Space → ℝ}

theorem switch (hs : 0 < s) (hb : 0 < b) (h : b ≤ s) (c : Plane)
    (ht : Tests μ w (endpoint s c t)) (hf : Family f k l) (hc : close e f) :
    potential μ b k t w ≤ potential μ s k t w + (1-b/s+e/2)*amount μ w := by
  have hp := div_pos hb hs
  have hu := (div_le_one hs).mpr h
  obtain ⟨g,L,hg,hz⟩ := transformed hp hu hf
  have hh := charge_bound ht hf hg (change hp hu hc hz)
  rw [charge_eq hs,charge_eq hs] at hh
  have hi : (fun x => kernel s (fun x => k (x/(b/s))) t x) = kernel b k t := by
    funext x
    simp only [kernel,spread]
    congr 1
    field_simp
  change kernel s (fun x => k (x/(b/s))) t = kernel b k t at hi
  rw [charge,hi] at hh
  have hm' : 0 ≤ amount μ w := integral_nonneg ht.1.pos
  rcases hm'.eq_or_lt with hz|hm
  · simp [potential,←hz]
  have h2 : 0 < 2*amount μ w := by positivity
  rw [potential,potential,div_le_iff₀ h2,add_mul,div_mul_cancel₀ _ h2.ne']
  unfold charge at hh ⊢
  linarith

end CountingBounds.Rescale
end

/-!
# Separating the surviving prefixes from new rings at the left boundary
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

def fresh (D : ℝ) (F : S × Record → ℝ → ℝ≥0∞) (d : S × Record) :=
  {z : S × Record | D < last z.2}.indicator (Arrival.start D F) d

theorem fresh_meas (D : ℝ) {F : S × Record → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F)) : Measurable (fresh D F) :=
  (start_meas D hf).indicator (measurableSet_lt measurable_const (last_meas.comp measurable_snd))

omit [MeasurableSpace S] in
theorem decompose (D : ℝ) (F : S × Record → ℝ → ℝ≥0∞) (d : S × Record) :
    Arrival.start D F d = visible F d D + fresh D F d := by
  by_cases hh : last d.2 ≤ D
  · simp [fresh,visible,Set.indicator,hh,not_lt.mpr hh,Arrival.start,beginAt]
  simp [fresh,visible,Set.indicator,hh,lt_of_not_ge hh]

theorem boundary (μ : Measure Space) [IsProbabilityMeasure μ] (ρ : Measure S)
    (s : ℝ) (hk : Continuous k)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (hD : 0 ≤ D) (T : ℝ) :
    (∫⁻ d, roll D T (jumps μ s k A) d ∂ρ.prod (reference T)) ≤
      ∫⁻ d, fresh D (values μ s k A) d ∂ρ.prod (reference T) := by
  have hj := roll_meas D T (jumps_meas μ s hk ha)
  have hv := fresh_meas D (values_meas μ s hk ha)
  rw [lintegral_prod _ hj.aemeasurable,lintegral_prod _ hv.aemeasurable]
  apply lintegral_mono
  intro z
  refine le_trans ?_ (arrivals hD T (F := fun r => fresh D (values μ s k A) (z,r))
    (hv.comp measurable_prodMk_left))
  apply lintegral_mono_ae
  filter_upwards [reference_good T] with r hr
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh : D < last (put r t) := by
    rw [last_put]
    exact lt_of_le_of_lt (le_begin _ _) ht.1
  rw [fresh,indicator_of_mem (show (z,put r t) ∈ {d : S × Record | D < last d.2} from hh)]
  exact (same_price μ s k ha z hr ht).le

end CountingBounds.Rescale
end

/-!
# Both endpoint potentials survive cancellation on every subinterval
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

def bank (ρ : Measure S) (μ : Measure Space) (A : S × Record → ℝ → Plane)
    (s : ℝ) (k : ℝ → ℝ) (u : ℝ) :=
  ∫⁻ d, values μ s k A d u ∂ρ.prod (reference u)
def rate (ρ : Measure S) (μ : Measure Space) (A : S × Record → ℝ → Plane) (u : ℝ) :=
  ∫⁻ d, losses μ A d u ∂ρ.prod (reference u)
def paid (ρ : Measure S) (μ : Measure Space) (A : S × Record → ℝ → Plane) (D T : ℝ) :=
  ∫⁻ u in Ioc D T, rate ρ μ A u

theorem period (hw : IsBrownianReal coord W) (hn : Raw P N) (hD : 0 ≤ D) (hT : D ≤ T)
    (hs : 0 < s) (hu : s ≤ 1) (he : 0 ≤ e) (hf : Family f k l)
    (hc : ∀ u ∈ Icc D T, Certified (model W b y) s e k l u)
    (h : allowed (trialLaw (model W b y) ρ P) N T A Y) (hb : Link.capped A) :
    let ν := model W b y
    pace s * ENNReal.ofReal (T-D) + bank ρ ν A s k D ≤
      Records.factor s e * paid ρ ν A D T + bank ρ ν A s k T := by
  let ν := model W b y
  have hv := values_meas ν s hf.cont.1 h.1
  have hm : Measurable (fun d => visible (values ν s k A) d D) := (visible_meas hv).comp (measurable_prodMk_right (y := D))
  have hp : Measurable (fun d => pace s * roll D T (stocks ν A) d) := (measurable_const (a := pace s)).mul (roll_meas D T (stocks_meas ν h.1))
  have hi := ne_top_of_le_ne_top h.2.2.2 (expense hw hn hD h hb)
  have hh := sum_balance (a := 1) (c := Records.factor s e) (ν := ρ.prod (reference T))
    (M := fun d => pace s * roll D T (stocks ν A) d + visible (values ν s k A) d D)
    (hp.add hm) (roll_meas D T (losses_meas ν h.1)) (terminal_meas hv T)
    (by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (reference_good T)] with d hd
      have h₀ := record_balance hw b y (obey h.1 hb d) (hD.trans (le_begin d.2 D))
        (begin_le hD hT hd) (past_begin hd D) hs hu he hf
        (fun u hu => hc u ⟨(le_begin d.2 D).trans hu.1,hu.2⟩)
      rw [one_mul,add_assoc,←decompose]
      exact h₀)
    (boundary ν ρ s hf.cont.1 h.1 hD T) (small T h.1 hb hc) ENNReal.ofReal_ne_top hi
  rw [one_mul,lintegral_add_left hp,lintegral_const_mul _ (roll_meas D T (stocks_meas ν h.1)),
    active_seed ρ hD hT hv,timeline ρ hD T (losses_meas ν h.1)] at hh
  have hd : (∫⁻ d, roll D T (stocks ν A) d ∂ρ.prod (reference T)) =
      ENNReal.ofReal (T-D) := duration hw hn hD h hb
  rw [hd] at hh
  exact hh

end CountingBounds.Rescale
end

/-!
# A native cost function and certified bank balances on every shorter window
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

def cash (ρ : Measure S) (μ : Measure Space) (A : S × Record → ℝ → Plane) (u : ℝ) :=
  (paid ρ μ A 0 u).toReal

structure Run (W : Measure DriverPath) (y : Plane) (ρ : Measure S)
    (A : S × Record → ℝ → Plane) (T : ℝ) : Prop where
  driver : IsBrownianReal coord W
  policy : Measurable[Canonical.predictable S] (Function.uncurry A)
  capped : Link.capped A
  finite : paid ρ (model W 0 y) A 0 T ≠ ∞
  unit : ∀ u ∈ Icc 0 T, (∫⁻ d, stocks (model W 0 y) A d u ∂ρ.prod (reference u)) = 1
  block : ∀ D u, 0 ≤ D → D ≤ u → u ≤ T → ∀ (s e : ℝ) {f k l},
    0 < s → s ≤ 1 → 0 ≤ e → Family f k l →
    (∀ t ∈ Icc D u, Certified (model W 0 y) s e k l t) →
    pace s * ENNReal.ofReal (u-D) + bank ρ (model W 0 y) A s k D ≤
      Records.factor s e * paid ρ (model W 0 y) A D u + bank ρ (model W 0 y) A s k u

theorem run (hw : IsBrownianReal coord W) (hn : Raw P N)
    (h : allowed (trialLaw (model W 0 y) ρ P) N T A Y) (hb : Link.capped A) :
    Run W y ρ A T ∧
      paid ρ (model W 0 y) A 0 T ≤ cost (trialLaw (model W 0 y) ρ P) Y := by
  have hi := expense hw hn le_rfl h hb
  rw [timeline ρ le_rfl T (losses_meas _ h.1)] at hi
  refine ⟨⟨hw,h.1,hb,ne_top_of_le_ne_top h.2.2.2 hi,?_,?_⟩,hi⟩
  · intro u hu
    obtain ⟨_,hh,_⟩ := shorter hn hu.2 h
    exact normalized hw hn hu.1 hh hb
  intro D u hd hu ht s e f k l hs hh he hf hc
  obtain ⟨_,hh',_⟩ := shorter hn ht h
  exact period hw hn hd hu hs hh he hf hc hh' hb

omit [IsProbabilityMeasure W] [IsProbabilityMeasure ρ] in
theorem Run.fin (h : Run W y ρ A T) (hd : 0 ≤ D) (hu : u ≤ T) :
    paid ρ (model W 0 y) A D u ≠ ∞ :=
  ne_top_of_le_ne_top h.finite (lintegral_mono_set (Ioc_subset_Ioc hd hu))

omit [IsProbabilityMeasure W] [IsProbabilityMeasure ρ] in
theorem Run.diff (h : Run W y ρ A T) (hd : 0 ≤ D) (ht : D ≤ u) (hu : u ≤ T) :
    (paid ρ (model W 0 y) A D u).toReal =
      cash ρ (model W 0 y) A u - cash ρ (model W 0 y) A D := by
  have he : paid ρ (model W 0 y) A 0 u =
      paid ρ (model W 0 y) A 0 D + paid ρ (model W 0 y) A D u := by
    unfold paid
    rw [←Ioc_union_Ioc_eq_Ioc hd ht,lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [cash,cash,he,ENNReal.toReal_add (h.fin le_rfl (ht.trans hu)) (h.fin hd hu)]
  ring

end CountingBounds.Rescale
end

/-!
# Cheap independent directions give a pointwise lower bound and a uniform capital cap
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

omit [IsProbabilityMeasure W] [IsProbabilityMeasure ρ] in
theorem Run.obey (h : Run W y ρ A T) (d : S × Record) : Limited (A d) :=
  Arrival.obey h.policy h.capped d

omit [IsProbabilityMeasure ρ] in
theorem Run.lower (h : Run W y ρ A T) (ht : t ∈ Icc 0 T) (hs : 0 < s)
    (hx : Cheap W 0 t (1/s)) :
    ENNReal.ofReal s ≤ rate ρ (model W 0 y) A t := by
  let ν := model W 0 y
  have hh : ENNReal.ofReal s =
      ∫⁻ d, ENNReal.ofReal s * stocks ν A d t ∂ρ.prod (reference t) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h.unit t ht,mul_one]
  rw [hh,rate]
  refine lintegral_mono fun d => ?_
  rw [stocks,mass,←ENNReal.ofReal_mul hs.le]
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 ≤ amount ν (weight (A d) d.2 t) := integral_nonneg (weight_pos _ _ _)
  rcases hm.eq_or_lt with hz|hp
  · rw [←hz,mul_zero]
    exact integral_nonneg (due_pos _ _ _)
  have hf := positive_cost hs (A d)
    (test h.driver hs le_rfl ht.1 hx (h.obey d) y _ d.2) hp
  rw [mul_comm]
  exact (le_div_iff₀ hs).mp hf

omit [IsProbabilityMeasure W] [IsProbabilityMeasure ρ] in
theorem Run.cap (h : Run W y ρ A T) (ht : t ∈ Icc 0 T)
    (hc : Certified (model W 0 y) s e k l t) :
    bank ρ (model W 0 y) A s k t ≤ capital e := by
  have hi : capital e =
      ∫⁻ d, capital e * stocks (model W 0 y) A d t ∂ρ.prod (reference t) := by
    rw [lintegral_const_mul' _ _ (show capital e ≠ ∞ from ENNReal.ofReal_ne_top),
      h.unit t ht,mul_one]
  rw [hi]
  exact lintegral_mono fun d => price_le hc (h.obey d) _

omit [IsProbabilityMeasure W] [IsProbabilityMeasure ρ] in
theorem Run.real (h : Run W y ρ A T) (hd : 0 ≤ D) (ht : D ≤ u) (hu : u ≤ T)
    (hs : 0 < s) (hs' : s ≤ 1) (he : 0 ≤ e) (hf : Family f k l)
    (hc : ∀ t ∈ Icc D u, Certified (model W 0 y) s e k l t) :
    let μ := model W 0 y
    4*s/3 * (u-D) + (bank ρ μ A s k D).toReal ≤
      (1+defect e (1/s^2))*(cash ρ μ A u-cash ρ μ A D) + (bank ρ μ A s k u).toReal := by
  have hf' := h.fin hd hu
  have hj := ne_top_of_le_ne_top (show capital e ≠ ∞ from ENNReal.ofReal_ne_top)
    (h.cap ⟨hd,ht.trans hu⟩ (hc _ ⟨le_rfl,ht⟩))
  have hm := ne_top_of_le_ne_top (show capital e ≠ ∞ from ENNReal.ofReal_ne_top)
    (h.cap ⟨hd.trans ht,hu⟩ (hc _ ⟨ht,le_rfl⟩))
  have hx := h.block D u hd ht hu s e hs hs' he hf hc
  unfold pace Records.factor at hx
  have hh := ENNReal.toReal_mono (by finiteness) hx
  rw [ENNReal.toReal_add (by finiteness) hj,ENNReal.toReal_add (by finiteness) hm,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*s/3),
    ENNReal.toReal_ofReal (signed_factor hs hs' he),ENNReal.toReal_ofReal (sub_nonneg.mpr ht),
    h.diff hd ht hu] at hh
  exact hh

end CountingBounds.Rescale
end

/-!
# A five-twelfths payment in the first time unit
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

theorem first_cheap (hw : IsBrownianReal coord W) (ht : t ∈ Ioc (0:ℝ) 1) :
    0 < t-t^3/3 ∧ Cheap W 0 t (1/(t-t^3/3)) := by
  have hp := ht.1
  have hh : t^2 ≤ 1 := pow_le_one₀ hp.le ht.2
  have hi : 0 < t-t^3/3 := by nlinarith
  refine ⟨hi,(start hw hp le_rfl).mono ?_⟩
  rw [le_div_iff₀ hi]
  field_simp
  nlinarith [sq_nonneg (t^2)]

theorem first_integral :
    (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (t-t^3/3)) = ENNReal.ofReal (5/12) := by
  have hc : Continuous (fun t : ℝ => t-t^3/3) := by fun_prop
  rw [←ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := ht.1
      have : t^2 ≤ 1 := pow_le_one₀ ht'.le ht.2
      change (0 : ℝ) ≤ t-t^3/3
      nlinarith),←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun x : ℝ => x^3/3)
      (continuous_id.intervalIntegrable _ _)
      (by exact (show Continuous (fun x : ℝ => x^3/3) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_div,integral_id,integral_pow]
  norm_num

omit [IsProbabilityMeasure ρ] in
theorem Run.first (h : Run W y ρ A T) (ht : 1 ≤ T) :
    5/12 ≤ cash ρ (model W 0 y) A 1 := by
  apply (ENNReal.ofReal_le_iff_le_toReal (h.fin le_rfl ht)).mp
  rw [←first_integral]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hv
  have hh := first_cheap h.driver hv
  exact h.lower ⟨hv.1.le,hv.2.trans ht⟩ hh.1 hh.2

end CountingBounds.Rescale
end

/-!
# Startup bounds at every grid point and between grid points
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

theorem s_pos (n : ℕ) : 0 < scale n := by
  have := gap_pos n
  unfold scale;positivity

theorem s_le (n : ℕ) : scale n ≤ 1 := by
  have := gap_pos n
  rw [scale]
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem s_min (n : ℕ) : 1-gap n ≤ scale n := by
  have := gap_pos n
  rw [scale,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (gap n)]

theorem grid_step (n : ℕ) : tick n ≤ tick (n+1) := by rw [tick_step];linarith

theorem Run.on_grid (h : Run W y ρ A T) (n : ℕ) (hl : tick n ≤ u) (hu : u ≤ T) :
    (1-gap n)*(u-tick n) ≤
      cash ρ (model W 0 y) A u - cash ρ (model W 0 y) A (tick n) := by
  rw [←h.diff (tick_pos n).le hl hu]
  refine le_trans (mul_le_mul_of_nonneg_right (s_min n) (sub_nonneg.mpr hl))
    ((ENNReal.ofReal_le_iff_le_toReal (h.fin (tick_pos n).le hu)).mp ?_)
  rw [ENNReal.ofReal_mul (s_pos _).le,←Real.volume_Ioc,←setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact h.lower ⟨(tick_pos n).le.trans ht.1.le,ht.2.trans hu⟩ (s_pos n) (budget h.driver n ht.1.le)

theorem Run.grids (h : Run W y ρ A T) (n : ℕ) (hl : tick n ≤ T) :
    5/12 + (tick n-1) - (5/9)*(1/3-gap n) ≤ cash ρ (model W 0 y) A (tick n) := by
  induction n with
  | zero =>
    simpa [tick,gap] using h.first (by simpa [tick] using hl)
  | succ n ih =>
    have hi := ih ((grid_step n).trans hl)
    have hh := h.on_grid n (grid_step n) hl
    rw [gap_step]
    linarith only [hi,hh,tick_step n,congrArg (fun x => gap n*x) (tick_step n)]

end CountingBounds.Rescale
end
