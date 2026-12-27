module

public import CountingBounds.Model.Loss

@[expose] public section

/-!
# Predictable cumulative energy without a height or integrability hypothesis
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T u v : ℝ}

def paid (A : S × Record → ℝ → Plane) (d : S × Record) (u : ℝ) :=
  ∫⁻ t in Ioc 0 u, ENNReal.ofReal (q (A d t))

/-- The elementary operation of moving the clock back is predictable. -/
theorem rewind :
    Measurable[(Canonical.predictable S).prod (inferInstance : MeasurableSpace ℝ),
      Canonical.predictable S]
      (fun p : ((S × Record) × ℝ) × ℝ => (p.1.1,min p.1.2 p.2)) := by
  let : MeasurableSpace ((S × Record) × ℝ) := Canonical.predictable S
  apply measurable_generateFrom
  rintro _ ⟨t,C,hc,rfl⟩
  have h : MeasurableSet[Canonical.predictable S] (C ×ˢ Ioi t) :=
    MeasurableSpace.measurableSet_generateFrom ⟨t,C,hc,rfl⟩
  convert h.prod (measurableSet_Ioi (a := t)) using 1
  ext z
  simp [lt_min_iff,and_assoc]

theorem paid_pred (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    Measurable[Canonical.predictable S] (Function.uncurry (paid A)) := by
  let : MeasurableSpace ((S × Record) × ℝ) := Canonical.predictable S
  let f := fun p : ((S × Record) × ℝ) × ℝ =>
    if p.2 ∈ Ioc 0 p.1.2 then ENNReal.ofReal (q (A p.1.1 (min p.1.2 p.2))) else 0
  have hf : Measurable f :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (clock_meas.comp measurable_fst)))
      (measurable_q.comp (ha.comp rewind)).ennreal_ofReal measurable_const
  have he : Function.uncurry (paid A) = fun z => ∫⁻ t, f (z,t) := by
    funext z
    rw [Function.uncurry_apply_pair,paid,←lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro t
    by_cases h : t ∈ Ioc 0 z.2
    · simp only [f,h,indicator_of_mem,↓reduceIte,min_eq_right h.2]
    · simp only [f,h,indicator_of_notMem h,↓reduceIte]
  rw [he]
  exact hf.lintegral_prod_right'

omit [MeasurableSpace S] in
theorem paid_mono (A : S × Record → ℝ → Plane) (d : S × Record) :
    Monotone (paid A d) := fun _ _ h => lintegral_mono_set (Ioc_subset_Ioc le_rfl h)

end CountingBounds.Trim
end

/-!
# Limit the raw power and accumulated energy on every possible record
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T u v : ℝ}

def limit (A : S × Record → ℝ → Plane) (k n : ℕ) (d : S × Record) (t : ℝ) : Plane :=
  if paid A d t ≤ (k : ℝ≥0∞) ∧ q (A d t) ≤ (n:ℝ) then A d t else 0

theorem pred (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) (k n : ℕ) :
    Measurable[Canonical.predictable S] (Function.uncurry (limit A k n)) :=
  Measurable.ite ((measurableSet_le (paid_pred ha) measurable_const).inter
    (measurableSet_le (measurable_q.comp ha) measurable_const)) ha measurable_const

omit [MeasurableSpace S] in
theorem bounded (A : S × Record → ℝ → Plane) (k n : ℕ) (d : S × Record) (t : ℝ) :
    q (limit A k n d t) ≤ n := by
  unfold limit
  split
  next h => exact h.2
  next => simp [q]

omit [MeasurableSpace S] in
theorem limited (A : S × Record → ℝ → Plane) (k n : ℕ) (d : S × Record) :
    paid (limit A k n) d ≤ paid A d := by
  intro t
  apply lintegral_mono
  intro u
  apply ENNReal.ofReal_le_ofReal
  unfold limit
  split
  · exact le_rfl
  · simpa [q] using q_nonneg (A d u)

omit [MeasurableSpace S] in
theorem step (A : S × Record → ℝ → Plane) (k n : ℕ) (d : S × Record)
    (hu : 0 ≤ u) (huv : u ≤ v) (hl : (v-u)*n ≤ 1)
    (h : paid (limit A k n) d u ≤ (k:ℝ≥0∞)+1) :
    paid (limit A k n) d v ≤ (k:ℝ≥0∞)+1 := by
  unfold paid at h ⊢
  rw [←Ioc_union_Ioc_eq_Ioc hu huv,lintegral_union measurableSet_Ioc
    (Ioc_disjoint_Ioc_of_le le_rfl)]
  by_cases hh : paid A d u ≤ k
  · apply add_le_add ((limited A k n d u).trans hh)
    refine le_trans (b := ∫⁻ _ in Ioc u v, ENNReal.ofReal (n:ℝ))
      (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (bounded A k n d t))) ?_
    rw [setLIntegral_const,Real.volume_Ioc,mul_comm,
      ←ENNReal.ofReal_mul (sub_nonneg.mpr huv), ENNReal.ofReal_le_one]
    exact hl
  · suffices hz : (∫⁻ t in Ioc u v, ENNReal.ofReal (q (limit A k n d t))) = 0 by
      rw [hz,add_zero];exact h
    refine (lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_).trans (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : ¬paid A d t ≤ (k:ℝ≥0∞) := fun he => hh ((paid_mono A d ht.1.le).trans he)
    simp [limit,ht',q]

end CountingBounds.Trim
end

/-!
# Reverse Fatou followed by dominated convergence for two cutoffs
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ≥0∞} {F : ℕ → ℕ → Ω → ℝ≥0∞} {b : ℝ≥0∞}

/-- The inner limit only has to agree eventually at each point. -/
theorem two_limits (h : ∀ k n, b ≤ ∫⁻ x, F k n x ∂μ)
    (hm : ∀ k n, Measurable (F k n))
    (hrow : ∀ k, ∃ u : Ω → ℝ≥0∞, (∫⁻ x, u x ∂μ) ≠ ∞ ∧ ∀ n, F k n ≤ᵐ[μ] u)
    (hg : (∫⁻ x, g x ∂μ) ≠ ∞)
    (hdom : ∀ k, ∀ᵐ x ∂μ, limsup (fun n => F k n x) atTop ≤ g x)
    (hp : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, Tendsto (fun n => F k n x) atTop (𝓝 (f x))) :
    b ≤ ∫⁻ x, f x ∂μ := by
  let r := fun k x => limsup (fun n => F k n x) atTop
  have hr (k) : Measurable (r k) := by
    simp only [r,limsup_eq_iInf_iSup_of_nat]
    exact .iInf fun _ => .iSup fun i => .iSup fun _ => hm k i
  have hle (k) : b ≤ ∫⁻ x, r k x ∂μ := by
    obtain ⟨v,hv,h'⟩ := hrow k
    refine le_trans ?_ (limsup_lintegral_le v (hm k) h' hv)
    refine le_limsup_of_le (h := ?_)
    intro a ha
    obtain ⟨n,hn⟩ := ha.exists
    exact (h k n).trans hn
  have hb (k) : r k ≤ᵐ[μ] g := hdom k
  have he : ∀ᵐ x ∂μ, Tendsto (fun k => r k x) atTop (𝓝 (f x)) := by
    filter_upwards [hp] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ hy => hy.limsup_eq.symm)
  exact ge_of_tendsto (tendsto_lintegral_of_dominated_convergence g hr hb hg he)
    (Eventually.of_forall hle)

end CountingBounds.Trim
end

/-!
# Two-sided estimates comparing physical loss, signal energy and command energy
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T u v : ℝ}

def free (T : ℝ) (w : Space) :=
  ∫⁻ u in Ioc 0 T, ENNReal.ofReal (q (signal u w))

theorem free_meas (T : ℝ) : Measurable (free T) :=
  (measurable_q.comp (signal_meas.comp measurable_swap)).ennreal_ofReal.lintegral_prod_right'

theorem free_finite (T : ℝ) (w : Space) : free T w ≠ ∞ := by
  rw [free,←ofReal_integral_eq_lintegral_ofReal (Cluster.q_int 0 T w)
    (ae_of_all _ fun _ => q_nonneg _)]
  exact ENNReal.ofReal_ne_top

theorem square (x y : Plane) :
    ENNReal.ofReal (q (x-y)) ≤ 2*ENNReal.ofReal (q x)+2*ENNReal.ofReal (q y) := by
  have h : q (x-y) ≤ 2*q x+2*q y := by
    simp only [q,Prod.fst_sub,Prod.snd_sub]
    nlinarith [sq_nonneg (x.1+y.1),sq_nonneg (x.2+y.2)]
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (q_nonneg _))
    (mul_nonneg (by norm_num) (q_nonneg _)),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at he
  exact he

theorem distance (T : ℝ) (w : Space) (a : ℝ → Plane) :
    Probe.spent w a 0 T ≤ 2*free T w+2*∫⁻ u in Ioc 0 T, ENNReal.ofReal (q (a u)) := by
  have hm : Measurable (fun u => 2 * ENNReal.ofReal (q (signal u w))) :=
    measurable_const.mul (measurable_q.comp (Drivers.paths w).measurable).ennreal_ofReal
  unfold free
  rw [←lintegral_const_mul' _ _ (by norm_num),←lintegral_const_mul' _ _ (by norm_num),
    ←lintegral_add_left hm]
  exact lintegral_mono fun _ => square _ _

omit [MeasurableSpace S] in
theorem command (T : ℝ) (w : Space) (A : S × Record → ℝ → Plane) (d : S × Record) :
    paid A d T ≤ 2*free T w+2*Probe.spent w (A d) 0 T := by
  have h := distance T w (fun u => signal u w-A d u)
  simpa only [paid,Probe.spent,sub_sub_cancel] using h

end CountingBounds.Trim
end

/-!
# Only finitely many old and zero-command hit times must be protected
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T u v : ℝ}

theorem observed_times {D : Set Plane} {M : Measure Plane} {r : Record}
    (h : (M.restrict D).map Prod.fst = onTime r.2) :
    ∀ᵐ z ∂M, z ∈ D → z.1 ∈ Set.range r.2 := by
  apply (ae_restrict_iff (measurable_fst (finite_range r.2).measurableSet)).mp
  have ht : ∀ᵐ t ∂(M.restrict D).map Prod.fst, t ∈ Set.range r.2 := by
    rw [h,ae_iff,onTime,_root_.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    simp [Measure.dirac_apply]
  exact ae_of_ae_map measurable_fst.aemeasurable ht

omit [MeasurableSpace S] [MeasurableSpace Γ] in
theorem survives {x : Space × S × Γ} {r s : Record} {k : ℕ}
    (hr : Solve.realizable N T A x r)
    (hs : Solve.realizable N T (fun _ _ => 0) x s)
    (hh : paid A (x.2.1,r) T ≤ k) :
    ∀ᶠ n : ℕ in atTop, Solve.realizable N T (limit A k n) x r := by
  let d := (x.2.1,r)
  have bound (y : Record) :
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.range y.2, q (A d t) ≤ n := by
    have hl : ∀ᶠ n : ℕ in atTop, ∀ i, q (A d (y.2 i)) ≤ n :=
      eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hl] with n hn t ht
    obtain ⟨i,rfl⟩ := ht
    exact hn i
  filter_upwards [bound r,bound s] with n hn hm
  refine ⟨hr.1,Eq.trans ?_ hr.2⟩
  apply congrArg (Measure.map Prod.fst)
  apply Measure.restrict_congr_set
  filter_upwards [observed_times hr.2,observed_times hs.2] with z hz hz'
  change (z.1 ∈ Ioc 0 T ∧ z.2 ∈ Ioc 0 (q (signal z.1 x.1-limit A k n d z.1))) ↔
    (z.1 ∈ Ioc 0 T ∧ z.2 ∈ Ioc 0 (q (signal z.1 x.1-A d z.1)))
  by_cases hi : z.1 ∈ Ioc 0 T
  · have hp : paid A d z.1 ≤ k := (paid_mono A d hi.2).trans hh
    by_cases hb : q (A d z.1) ≤ n
    · rw [limit,ite_eq_left ⟨hp,hb⟩]
    rw [limit,ite_eq_right (fun h => hb h.2)]
    exact ⟨fun h => (hb (hm _ (hz' h))).elim,fun h => (hb (hn _ (hz h))).elim⟩
  · simp [hi]

end CountingBounds.Trim
end

/-!
# A deterministic energy cap and eventual pointwise agreement
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T u v : ℝ}

omit [MeasurableSpace S] in
theorem payment (A : S × Record → ℝ → Plane) (k n : ℕ) (d : S × Record) (T : ℝ) :
    paid (limit A k n) d T ≤ (k:ℝ≥0∞)+1 := by
  let b := (n:ℝ)+1
  have hb : 0 < b := by unfold b;positivity
  have h (i : ℕ) : paid (limit A k n) d (i/b) ≤ (k:ℝ≥0∞)+1 := by
    induction i with
    | zero => simp [paid]
    | succ i ih =>
      refine step A k n d (by positivity) (by gcongr;omega) ?_ ih
      rw [←sub_div]
      push_cast
      rw [add_sub_cancel_left,div_mul_eq_mul_div,one_mul,div_le_iff₀ hb,one_mul]
      unfold b
      linarith
  obtain ⟨i,hi⟩ := exists_nat_gt (T*b)
  exact (paid_mono _ _ ((le_div_iff₀ hb).mpr hi.le)).trans (h i)

omit [MeasurableSpace S] in
theorem eventually_fixed (A : S × Record → ℝ → Plane) {d : S × Record} {k : ℕ}
    (h : paid A d T ≤ k) {u : ℝ} (hu : u ≤ T) :
    ∀ᶠ n : ℕ in atTop, limit A k n d u = A d u := by
  have hh := (paid_mono A d hu).trans h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (q (A d u)))] with n hn
  exact ite_eq_left ⟨hh,hn⟩

end CountingBounds.Trim
end

/-!
# Finite expected loss and finite free energy control expected command energy
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {μ : Measure Space} [IsProbabilityMeasure μ] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T : ℝ}

def baseline (T : ℝ) (x : Space × S × Γ) := free T x.1
def effort (T : ℝ) (A : S × Record → ℝ → Plane) (Y : Space × S × Γ → Record)
    (x : Space × S × Γ) := paid A (x.2.1,Y x) T

abbrev trialLaw (μ : Measure Space) (ρ : Measure S) (P : Measure Γ) := μ.prod (ρ.prod P)

theorem effort_meas (T : ℝ) (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (hy : Measurable Y) : Measurable (effort T A Y) :=
  ((paid_pred ha).mono Canonical.predictable_le le_rfl).comp
    ((measurable_snd.fst.prodMk hy).prodMk measurable_const)

theorem baseline_meas (S Γ : Type*) [MeasurableSpace S] [MeasurableSpace Γ] (T : ℝ) :
    Measurable (baseline (S := S) (Γ := Γ) T) := (free_meas T).comp measurable_fst

theorem finite_double {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hm : Measurable f)
    (hf : (∫⁻ x, f x ∂ν) ≠ ∞) (hg : (∫⁻ x, g x ∂ν) ≠ ∞) :
    (∫⁻ x, 2*f x+2*g x ∂ν) ≠ ∞ := by
  rw [lintegral_add_left (show Measurable (fun x => 2*f x) from measurable_const.mul hm),
    lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ (by norm_num)]
  finiteness

omit [IsProbabilityMeasure μ] in
theorem total_cost (hn : Raw P N) (h : allowed (trialLaw μ ρ P) N T A Y) :
    (∫⁻ x, Probe.charge T A Y x ∂trialLaw μ ρ P) = cost (trialLaw μ ρ P) Y :=
  (Compensation.count hn h.1 h.2.1 h.2.2.1).symm

omit [IsProbabilityMeasure μ] in
theorem effort_finite (hn : Raw P N) (h : allowed (trialLaw μ ρ P) N T A Y)
    (hfree : (∫⁻ x, baseline T x ∂trialLaw μ ρ P) ≠ ∞) :
    (∫⁻ x, effort T A Y x ∂trialLaw μ ρ P) ≠ ∞ := by
  have hcost := (total_cost hn h).trans_ne h.2.2.2
  exact ne_top_of_le_ne_top (finite_double (baseline_meas S Γ T) hfree hcost)
    (lintegral_mono fun _ => command _ _ _ _)

end CountingBounds.Trim
end

/-!
# Convergence of integrated loss along a fixed record below the energy limit
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T u v : ℝ}

theorem for_record (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (d : S × Record) (w : Space) {k : ℕ} (hk : paid A d T ≤ k) :
    Tendsto (fun n => Probe.spent w (limit A k n d) 0 T) atTop
      (𝓝 (Probe.spent w (A d) 0 T)) := by
  let h := fun t => 2*ENNReal.ofReal (q (signal t w)) + 2*ENNReal.ofReal (q (A d t))
  have hm : Measurable (fun t => 2*ENNReal.ofReal (q (signal t w))) :=
    measurable_const.mul (measurable_q.comp (Drivers.paths w).measurable).ennreal_ofReal
  have hf : (∫⁻ t in Ioc 0 T, h t) ≠ ∞ := by
    unfold h
    rw [lintegral_add_left hm,lintegral_const_mul' _ _ (by norm_num),
      lintegral_const_mul' _ _ (by norm_num)]
    have h0 := free_finite T w
    have h1 : paid A d T ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hk
    unfold free at h0
    unfold paid at h1
    finiteness
  apply tendsto_lintegral_of_dominated_convergence h _ _ hf
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_fixed A hk ht.2] with n hn
    rw [hn]
  · intro n
    exact (measurable_q.comp ((Drivers.paths w).measurable.sub
      (((pred ha k n).mono Canonical.predictable_le le_rfl).comp measurable_prodMk_left))).ennreal_ofReal
  · intro n
    apply ae_of_all
    intro t
    refine (square _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ bot_le))
    apply ENNReal.ofReal_le_ofReal
    unfold limit
    split
    · exact le_rfl
    · simpa [q] using q_nonneg (A d t)

end CountingBounds.Trim
end

/-!
# Admissible uniquely solved approximations with one integrable bound per energy limit
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {μ : Measure Space} [IsProbabilityMeasure μ] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T : ℝ}

omit [MeasurableSpace S] [MeasurableSpace Γ] in
theorem row_bound (T : ℝ) (A : S × Record → ℝ → Plane) (k n : ℕ)
    (Y : Space × S × Γ → Record) (x : Space × S × Γ) :
    Probe.charge T (limit A k n) Y x ≤ 2*baseline T x + 2*((k:ℝ≥0∞)+1) :=
  (distance _ _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (payment A k n _ T) bot_le))

theorem row_finite (hfree : (∫⁻ x, baseline T x ∂trialLaw μ ρ P) ≠ ∞) (k : ℕ) :
    (∫⁻ x, 2*baseline T x + 2*((k:ℝ≥0∞)+1) ∂trialLaw μ ρ P) ≠ ∞ := by
  exact finite_double (baseline_meas S Γ T) hfree
    (g := fun _ => (k:ℝ≥0∞)+1) (by rw [lintegral_const,measure_univ,mul_one]; finiteness)

theorem choose_record (hn : Raw P N) (hfree : (∫⁻ x, baseline T x ∂trialLaw μ ρ P) ≠ ∞)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) (k n : ℕ) :
    ∃ Y, allowed (trialLaw μ ρ P) N T (limit A k n) Y ∧
      ∀ᵐ x ∂trialLaw μ ρ P, ∀ r, Solve.realizable N T (limit A k n) x r → Y x = r := by
  have hp := pred ha k n
  obtain ⟨Z,hz,hs⟩ := Solve.resolve μ ρ T hn hp
  have hb : Solve.Bounded T (limit A k n) := fun s => ⟨n,fun r t _ => bounded A k n (s,r) t⟩
  have ht := hs.mono fun _ h => h.2 hb
  refine ⟨Z,⟨hp,hz,ht,?_⟩,hs.mono fun _ h => h.1⟩
  have he : cost (trialLaw μ ρ P) Z =
      ∫⁻ x, Probe.charge T (limit A k n) Z x ∂trialLaw μ ρ P :=
    Compensation.count hn hp hz ht
  rw [he]
  exact ne_top_of_le_ne_top (row_finite hfree k) (lintegral_mono (row_bound T A k n Z))

end CountingBounds.Trim
end

/-!
# Convergence of the physical costs under the common raw sample
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {μ : Measure Space} [IsProbabilityMeasure μ] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T : ℝ}

variable {Z : ℕ → ℕ → Space × S × Γ → Record}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem local_convergence (hn : Raw P N) (h : allowed (trialLaw μ ρ P) N T A Y)
    (hu : ∀ k n, ∀ᵐ x ∂trialLaw μ ρ P,
      ∀ r, Solve.realizable N T (limit A k n) x r → Z k n x = r) :
    ∀ᵐ x ∂trialLaw μ ρ P, ∀ k : ℕ, effort T A Y x ≤ k →
      Tendsto (fun n => Probe.charge T (limit A k n) (Z k n) x)
        atTop (𝓝 (Probe.charge T A Y x)) := by
  let A₀ : S × Record → ℝ → Plane := fun _ _ => 0
  have h0 : Measurable[Canonical.predictable S] (Function.uncurry A₀) := measurable_const
  have hB : Solve.Bounded T A₀ := fun _ => ⟨0,fun _ _ _ => by simp [A₀,q]⟩
  obtain ⟨Z₀,_,hs⟩ := Solve.bounded_solution μ ρ hn h0 hB
  have ha : ∀ᵐ x ∂trialLaw μ ρ P, ∀ k n : ℕ, ∀ r,
      Solve.realizable N T (limit A k n) x r → Z k n x = r :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hu k)
  filter_upwards [h.2.2.1,hs,ha] with x hx hzero hy k hk
  refine (for_record h.1 (x.2.1,Y x) x.1 hk).congr' ?_
  have hg : Solve.realizable N T A x (Y x) := hx
  filter_upwards [survives hg hzero hk] with n he
  rw [Probe.charge,hy _ _ _ he]

end CountingBounds.Trim
end

/-!
# Outer limit paid for by the original command energy
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {μ : Measure Space} [IsProbabilityMeasure μ] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T : ℝ}

def ceiling (T : ℝ) (A : S × Record → ℝ → Plane) (Y : Space × S × Γ → Record)
    (x : Space × S × Γ) := 2*baseline T x+2*(effort T A Y x+1)

theorem finite_ceiling (hn : Raw P N) (h : allowed (trialLaw μ ρ P) N T A Y)
    (hfree : (∫⁻ x, baseline T x ∂trialLaw μ ρ P) ≠ ∞) :
    (∫⁻ x, ceiling T A Y x ∂trialLaw μ ρ P) ≠ ∞ := by
  have hg : (∫⁻ x, effort T A Y x+1 ∂trialLaw μ ρ P) ≠ ∞ := by
    rw [lintegral_add_left (effort_meas T h.1 h.2.1),lintegral_const,measure_univ,mul_one]
    exact ENNReal.add_ne_top.mpr ⟨effort_finite hn h hfree,ENNReal.one_ne_top⟩
  exact finite_double (baseline_meas S Γ T) hfree hg

omit [MeasurableSpace S] [MeasurableSpace Γ] in
theorem dominate (k : ℕ) (Z : ℕ → Space × S × Γ → Record) (x : Space × S × Γ)
    (h : effort T A Y x ≤ k →
      Tendsto (fun n => Probe.charge T (limit A k n) (Z n) x) atTop
        (𝓝 (Probe.charge T A Y x))) :
    limsup (fun n => Probe.charge T (limit A k n) (Z n) x) atTop ≤ ceiling T A Y x := by
  rcases le_total (effort T A Y x) (k:ℝ≥0∞) with hh | hh
  · rw [(h hh).limsup_eq]
    exact (distance _ _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left le_self_add bot_le))
  · refine limsup_le_of_le (h := Eventually.of_forall fun n => ?_)
    exact (row_bound _ _ _ _ _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) bot_le))

end CountingBounds.Trim
end

/-!
# Every lower bound for uniformly bounded policies extends to all admissible records
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {μ : Measure Space} [IsProbabilityMeasure μ] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T : ℝ}

/-- No bound or auxiliary approximation hypothesis on the target policy. -/
theorem lift_bound (hn : Raw P N) (hfree : (∫⁻ x, baseline T x ∂trialLaw μ ρ P) ≠ ∞)
    {b : ℝ≥0∞}
    (hb : ∀ (B : S × Record → ℝ → Plane) Z, allowed (trialLaw μ ρ P) N T B Z →
      (∃ n : ℕ, ∀ z u, q (B z u) ≤ n) → b ≤ cost (trialLaw μ ρ P) Z)
    (h : allowed (trialLaw μ ρ P) N T A Y) :
    b ≤ cost (trialLaw μ ρ P) Y := by
  choose Z hc hu using fun k n => choose_record hn hfree h.1 k n
  have hlocal := local_convergence hn h hu
  let F := fun k n => Probe.charge T (limit A k n) (Z k n)
  rw [←total_cost hn h]
  refine two_limits (F := F) ?_ ?_ ?_ (finite_ceiling hn h hfree) ?_ ?_
  · intro k n
    unfold F
    rw [total_cost hn (hc k n)]
    exact hb _ _ (hc k n) ⟨n,bounded A k n⟩
  · exact fun k n => Probe.charge_meas _ (pred h.1 k n) (hc k n).2.1
  · exact fun k => ⟨_,row_finite hfree k,
      fun n => ae_of_all _ (row_bound T A k n (Z k n))⟩
  · intro k
    filter_upwards [hlocal] with x hx
    exact dominate k (Z k) x (hx k)
  · have hf := ae_lt_top (effort_meas T h.1 h.2.1) (effort_finite hn h hfree)
    filter_upwards [hlocal,hf] with x hx ht
    obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt ht.ne
    filter_upwards [eventually_ge_atTop k] with j hj
    exact hx j (hk.le.trans (Nat.cast_le.mpr hj))

end CountingBounds.Trim
end

/-!
# Restricting a solution pathwise to a shorter observation window
-/

noncomputable section
namespace CountingBounds.Trim
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Early
variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {A : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record} {T u v : ℝ}

omit [MeasurableSpace Γ] in
theorem restrict_one (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (hu : u ≤ T) {x : Space × S × Γ} (hr : Solve.Recover T (N x.2.2))
    {r : Record} (h : Solve.realizable N T A x r) :
    ∃ s : Record, Solve.realizable N u A x s ∧ Through r s u ∧ (s.1 : ℝ≥0∞) ≤ r.1 := by
  have hm := loss_predictable ha x.1
  let L := rateAt (Compensation.loss A x.1) x.2.1
  obtain ⟨n,z,hz,he⟩ := Solve.lift_solution hr (gate_strip T L)
    (gate_borel T (rate_meas hm _)) h
  obtain ⟨m,w,hw,ht⟩ := earlier_record hz (cause T hm _) u
  have hg : earlier (gate T L) u = gate u L := by
    funext s
    ext b
    simp only [earlier,gate,before,mem_inter_iff,mem_ofPred_eq,mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨⟨h.1.1,h.1.2.trans hu⟩,h.2⟩,h.1.2⟩⟩
  have ht' : Through r (record w) u := he.symm ▸ ht
  have hw' : Solve.realizable N u A x (record w) := by
    rw [hg] at hw
    refine ⟨hw.1.1.monotone,?_⟩
    change ((N x.2.2).restrict (gate u L (record w))).map Prod.fst = _
    rw [hw.2,Solve.atoms_time]
    rfl
  refine ⟨_,hw',ht',?_⟩
  rw [←time_mass hw'.2,←time_mass h.2]
  refine Measure.restrict_mono_set _ ?_ _
  intro b hb
  change b.1 ∈ Ioc 0 T ∧ b.2 ∈ Ioc 0 (L r b.1)
  have htime : b.1 ≤ u := hb.1.2
  have hh : Past r (record w) b.1 := fun v hv => ht' v (hv.le.trans htime)
  refine ⟨⟨hb.1.1,htime.trans hu⟩,?_⟩
  change b.2 ∈ Ioc 0 (q (signal b.1 x.1 - A (x.2.1,r) b.1))
  rw [Canonical.strict_past ha _ _ _ _ hh]
  exact hb.2

end CountingBounds.Trim
end
