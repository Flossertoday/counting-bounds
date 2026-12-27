module

public import CountingBounds.Evolution.Price

@[expose] public section

/-!
# Last arrival, lower cutoff and appending a single time
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T : ℝ} {r : Record} {n : ℕ}

def last : Record → ℝ
  | ⟨0,_⟩ => 0
  | ⟨n+1,x⟩ => x (Fin.last n)

def beginAt (D : ℝ) (r : Record) := max D (last r)

def put (r : Record) (t : ℝ) := stamp (r.1+1) (Fin.snoc r.2 t)

theorem last_meas : Measurable last := by
  apply by_length
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply _

theorem begin_meas (D : ℝ) : Measurable (beginAt D) := measurable_const.max last_meas

theorem last_put (r : Record) (t : ℝ) : last (put r t) = t :=
  Fin.snoc_last (α := fun _ : Fin (r.1+1) => ℝ) t r.2

theorem begin_put (r : Record) (h : D ≤ t) : beginAt D (put r t) = t := by
  rw [beginAt,last_put,max_eq_right h]

theorem past_last (h : Good T r) (i : Fin r.1) : r.2 i ≤ last r := by
  obtain ⟨_|n,x⟩ := r
  · exact Fin.elim0 i
  exact h.1.monotone (Fin.le_last _)

theorem last_le (hT : 0 ≤ T) (h : Good T r) : last r ≤ T := by
  obtain ⟨_|n,x⟩ := r
  · exact hT
  exact (h.2 (Fin.last n)).2

theorem past_begin (h : Good T r) (D : ℝ) (i : Fin r.1) : r.2 i ≤ beginAt D r :=
  (past_last h i).trans (le_max_right _ _)

theorem begin_le (hD : 0 ≤ D) (hT : D ≤ T) (h : Good T r) : beginAt D r ≤ T :=
  max_le hT (last_le (hD.trans hT) h)

theorem le_begin (r : Record) (D : ℝ) : D ≤ beginAt D r := le_max_left _ _

end CountingBounds.Arrival
end

/-!
# The new stamp is strictly last and leaves the control unchanged through it
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T : ℝ} {r : Record} {n : ℕ}

theorem later (h : Good T r) (ht : t ∈ Ioc (beginAt D r) T) (i : Fin r.1) : r.2 i < t :=
  (past_begin h D i).trans_lt ht.1

theorem put_good (hD : 0 ≤ D) (h : Good T r) (ht : t ∈ Ioc (beginAt D r) T) :
    Good T (put r t) := by
  have ht' : 0 < t := (hD.trans (le_begin r D)).trans_lt ht.1
  change Ordered _ _ (Fin.snoc (α := fun _ => ℝ) r.2 t)
  constructor
  · intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩|rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩|rfl
      · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
        exact h.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
      rw [Fin.snoc_castSucc,Fin.snoc_last]
      exact later h ht i
    exact False.elim ((Fin.le_last _).not_gt hij)
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  exact ⟨h.2,ht',ht.2⟩

theorem put_past (r : Record) (hu : u ≤ t) : Past r (put r t) u := by
  intro v hv
  have hn := (hv.trans_le hu).ne'
  simp only [put,stamp,mem_range,Fin.exists_fin_succ',Fin.snoc_castSucc,Fin.snoc_last,hn,or_false]

theorem initial (hT : u ≤ T) (h : Good u r) : Good T r :=
  ⟨h.1,fun i => ⟨(h.2 i).1,(h.2 i).2.trans hT⟩⟩

theorem prev_good (h : Good T r) (ht : last r ≤ t) : Good t r :=
  ⟨h.1,fun i => ⟨(h.2 i).1,(past_last h i).trans ht⟩⟩

end CountingBounds.Arrival
end

/-!
# Restriction of the ordered reference measure to shorter observations
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T : ℝ} {r : Record} {n : ℕ}

theorem active (hu : 0 ≤ u) (hT : u ≤ T) (F : Record → ℝ≥0∞) :
    (∫⁻ r, (Iic u).indicator (fun _ => F r) (last r) ∂reference T) =
      ∫⁻ r, F r ∂reference u := by
  rw [reference_integral,reference_integral]
  apply tsum_congr
  intro n
  let A := {x : Fin n → ℝ | Ordered 0 u x}
  let B := {x : Fin n → ℝ | Ordered 0 T x}
  have hs : A ⊆ B := fun x h => initial (r := stamp n x) hT h
  have he : ∫⁻ x in B, A.indicator (fun y => F (stamp n y)) x =
      ∫⁻ x in A, F (stamp n x) := by
    rw [lintegral_indicator (ordered_meas 0 u n).setOf,
      Measure.restrict_restrict (ordered_meas 0 u n).setOf,inter_eq_self_of_subset_left hs]
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (ordered_meas 0 T n).setOf] with x hx
  by_cases h : x ∈ A
  · rw [indicator_of_mem h,indicator_of_mem
      (show last (stamp n x) ∈ Iic u from last_le hu (r := stamp n x) h)]
  have hn : last (stamp n x) ∉ Iic u := fun h' => h (prev_good (r := stamp n x) hx h')
  rw [indicator_of_notMem hn,indicator_of_notMem h]

theorem one_time (D T : ℝ) (r : Record) (G : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioc (beginAt D r) T, G u) =
    ∫⁻ u in Ioc D T, (Iic u).indicator (fun _ => G u) (last r) := by
  rw [←lintegral_indicator measurableSet_Ioc,←lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ u : ℝ ∂volume, u ≠ last r from
    by simp [ae_iff]] with u hu
  by_cases h : u ∈ Ioc D T
  · rw [indicator_of_mem h]
    by_cases h' : last r ≤ u
    · rw [indicator_of_mem (show u ∈ Ioc (beginAt D r) T from
        ⟨max_lt h.1 (lt_of_le_of_ne h' (Ne.symm hu)),h.2⟩),indicator_of_mem (mem_Iic.mpr h')]
    rw [indicator_of_notMem (show u ∉ Ioc (beginAt D r) T from
      fun hv => h' ((le_max_right _ _).trans hv.1.le)),
      indicator_of_notMem (show last r ∉ Iic u from h')]
  rw [indicator_of_notMem h,indicator_of_notMem (show u ∉ Ioc (beginAt D r) T from
    fun hu => h ⟨(le_begin r D).trans_lt hu.1,hu.2⟩)]

end CountingBounds.Arrival
end

/-!
# The extra time variable accounts for the final coordinate without a factorial
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T : ℝ} {r : Record} {n : ℕ}

theorem expand {g : (Fin (n+1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x) = ∫⁻ y : Fin n → ℝ, ∫⁻ v : ℝ, g (Fin.snoc y v) := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm
  have hp : MeasurePreserving E volume
      (volume : Measure (Fin (n+1) → ℝ)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)).symm _
  rw [←hp.lintegral_comp hg]
  have he : (∫⁻ x, g (E x)) = ∫⁻ y : Fin n → ℝ, ∫⁻ v : ℝ, g (E (v,y)) :=
    lintegral_prod_symm _ (hg.comp hp.measurable).aemeasurable
  rw [he]
  simp only [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Equiv.coe_fn_mk,Fin.insertNth_last']

theorem simplex (hD : 0 ≤ D) (T : ℝ) {F : Record → ℝ≥0∞} (hf : Measurable F) (n : ℕ) :
    (∫⁻ y in {y : Fin n → ℝ | Ordered 0 T y}, ∫⁻ t in Ioc (beginAt D (stamp n y)) T,
      F (put (stamp n y) t)) ≤
      ∫⁻ x in {x : Fin (n+1) → ℝ | Ordered 0 T x}, F (stamp (n+1) x) := by
  have hs := (ordered_meas 0 T (n+1)).setOf
  rw [←lintegral_indicator hs,expand (g := {x : Fin (n+1) → ℝ | Ordered 0 T x}.indicator
    (fun x => F (stamp (n+1) x))) ((hf.comp (stamp_meas _)).indicator hs)]
  refine le_trans ?_ (setLIntegral_le_lintegral {y : Fin n → ℝ | Ordered 0 T y} _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (ordered_meas 0 T n).setOf] with y hy
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioc (beginAt D (stamp n y)) T) _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh : Good T (stamp n y) := hy
  exact le_of_eq (indicator_of_mem
    (show Fin.snoc (α := fun _ : Fin (n+1) => ℝ) y t ∈ {x | Ordered 0 T x}
      from put_good hD hh ht) (fun x => F (stamp (n+1) x))).symm

theorem arrivals (hD : 0 ≤ D) (T : ℝ) {F : Record → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ r, ∫⁻ t in Ioc (beginAt D r) T, F (put r t) ∂volume ∂reference T) ≤
      ∫⁻ r, F r ∂reference T := by
  rw [reference_integral,reference_integral]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective Nat.succ_injective
    (fun n => ∫⁻ x in {x : Fin n → ℝ | Ordered 0 T x}, F (stamp n x)))
  exact tsum_le_tsum (fun n => simplex hD T hf n)

end CountingBounds.Arrival
end

/-!
# Tonelli on the time interval following the last click
-/

noncomputable section
namespace CountingBounds.Arrival
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {D t u T : ℝ} {r : Record} {n : ℕ}

variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [SFinite ρ]
  {F : S × Record → ℝ → ℝ≥0∞}

def roll (D T : ℝ) (F : S × Record → ℝ → ℝ≥0∞) (d : S × Record) :=
  ∫⁻ u in Ioc (beginAt D d.2) T, F d u

def visible (F : S × Record → ℝ → ℝ≥0∞) (d : S × Record) (u : ℝ) :=
  (Iic u).indicator (fun _ => F d u) (last d.2)

theorem visible_meas (hf : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (visible F)) := by
  have hm := hf.indicator (measurableSet_le (last_meas.comp measurable_fst.snd)
    measurable_snd)
  convert hm using 1
  funext x
  simp only [visible,Function.uncurry,indicator,mem_Iic,mem_ofPred_eq,Function.comp_apply]

theorem roll_meas (D T : ℝ) (hf : Measurable (Function.uncurry F)) :
    Measurable (roll D T F) := by
  have he : roll D T F = fun d => ∫⁻ u in Ioc D T, visible F d u :=
    funext fun _ => one_time _ _ _ _
  rw [he]
  exact (visible_meas hf).lintegral_prod_right'

theorem active_seed (ρ : Measure S) (hu : 0 ≤ u) (hT : u ≤ T)
    (hf : Measurable (Function.uncurry F)) :
    (∫⁻ d, visible F d u ∂ρ.prod (reference T)) =
      ∫⁻ d, F d u ∂ρ.prod (reference u) := by
  have hm : Measurable (fun d => visible F d u) := (visible_meas hf).comp measurable_prodMk_right
  have hm' : Measurable (fun d => F d u) := hf.comp measurable_prodMk_right
  rw [lintegral_prod _ hm.aemeasurable,lintegral_prod _ hm'.aemeasurable]
  exact lintegral_congr fun z => active hu hT (fun r => F (z,r) u)

theorem timeline (ρ : Measure S) [SFinite ρ] (hD : 0 ≤ D) (T : ℝ)
    (hf : Measurable (Function.uncurry F)) :
    (∫⁻ d, roll D T F d ∂ρ.prod (reference T)) =
      ∫⁻ u in Ioc D T, ∫⁻ d, F d u ∂ρ.prod (reference u) := by
  have he : roll D T F = fun d => ∫⁻ u in Ioc D T, visible F d u :=
    funext fun _ => one_time _ _ _ _
  rw [he,lintegral_lintegral_swap (visible_meas hf).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact active_seed ρ (hD.trans hu.1.le) hu.2 hf

end CountingBounds.Arrival
end

/-!
# A new click is evaluated under the old command through the arrival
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

theorem same_rate (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (z : S) (r : Record) (hu : u ≤ t) (x : Space) :
    rate (A (z,put r t)) u x = rate (A (z,r)) u x := by
  rw [rate,rate,Canonical.strict_past ha z r (put r t) u (put_past r hu)]

theorem same_weight (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (z : S) (hr : ∀ i, r.2 i ≤ t) :
    weight (A (z,put r t)) (put r t) t = due (A (z,r)) r t := by
  have he (x : Space) : Polar.cost t (A (z,put r t)) x = Polar.cost t (A (z,r)) x :=
    setIntegral_congr_fun measurableSet_Ioc (fun _ hv => same_rate ha z r hv.2 x)
  funext x
  simp only [Records.weight,fixed,he,due,update]
  have hm : (∏ i, rate (A (z,put r t)) ((put r t).2 i) x) =
      (∏ i, rate (A (z,r)) (r.2 i) x) * rate (A (z,r)) t x := by
    change (∏ i : Fin (r.1+1), rate (A (z,put r t))
      (Fin.snoc (α := fun _ => ℝ) r.2 t i) x) = _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last,Fin.snoc_castSucc]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => same_rate ha z r (hr i) x)
      (same_rate ha z r (le_refl t) x)
  rw [hm,mul_assoc]

theorem same_price (μ : Measure Space) (s : ℝ) (k : ℝ → ℝ)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (z : S) (hr : Good T r) (ht : t ∈ Ioc (beginAt D r) T) :
    click μ s k (A (z,r)) r t =
      price μ s k (A (z,put r t)) (put r t) (beginAt D (put r t)) := by
  rw [begin_put _ ((le_begin r D).trans ht.1.le),Records.price,
    same_weight ha z (fun i => (later hr ht i).le)]
  rfl

end CountingBounds.Arrival
end

/-!
# All record integrals are Borel in the seed, record and time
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

def stocks (μ : Measure Space) (A : S × Record → ℝ → Plane) (d : S × Record) :=
  mass μ (A d) d.2
def losses (μ : Measure Space) (A : S × Record → ℝ → Plane) (d : S × Record) :=
  Records.loss μ (A d) d.2
def values (μ : Measure Space) (s : ℝ) (k : ℝ → ℝ) (A : S × Record → ℝ → Plane)
    (d : S × Record) := price μ s k (A d) d.2
def jumps (μ : Measure Space) (s : ℝ) (k : ℝ → ℝ) (A : S × Record → ℝ → Plane)
    (d : S × Record) := click μ s k (A d) d.2

abbrev Entry (S : Type*) := (S × Record) × ℝ
def account (A : S × Record → ℝ → Plane) (z : Entry S) :=
  Records.weight (A z.1) z.1.2 z.2
def arrived (A : S × Record → ℝ → Plane) (z : Entry S) :=
  due (A z.1) z.1.2 z.2

theorem input (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    Measurable (Function.uncurry (fun z : Entry S × Space => A z.1.1)) :=
  (ha.mono Canonical.predictable_le le_rfl).comp
    (measurable_fst.fst.fst.prodMk measurable_snd)

theorem account_meas (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    Measurable (Function.uncurry (account A)) :=
  read_weight (input ha) measurable_fst.fst.snd measurable_fst.snd measurable_snd

theorem arrived_meas (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    Measurable (Function.uncurry (arrived A)) :=
  (account_meas ha).mul (read_rate (input ha) measurable_fst.snd measurable_snd)

theorem stocks_meas (μ : Measure Space) [SFinite μ]
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    Measurable (Function.uncurry (stocks μ A)) :=
  (read_amount μ (account_meas ha)).ennreal_ofReal

theorem losses_meas (μ : Measure Space) [SFinite μ]
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    Measurable (Function.uncurry (losses μ A)) :=
  (read_amount μ (arrived_meas ha)).ennreal_ofReal

theorem values_meas (μ : Measure Space) [SFinite μ] (s : ℝ) (hk : Continuous k)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    Measurable (Function.uncurry (values μ s k A)) :=
  (read_price μ s hk measurable_snd (account_meas ha)).ennreal_ofReal

theorem jumps_meas (μ : Measure Space) [SFinite μ] (s : ℝ) (hk : Continuous k)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    Measurable (Function.uncurry (jumps μ s k A)) :=
  (read_price μ s hk measurable_snd (arrived_meas ha)).ennreal_ofReal

end CountingBounds.Arrival
end

/-!
# Summing the child prices costs no more than the parents' opening prices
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

def start (D : ℝ) (F : S × Record → ℝ → ℝ≥0∞) (d : S × Record) :=
  F d (beginAt D d.2)

theorem start_meas (D : ℝ) {F : S × Record → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F)) : Measurable (start D F) :=
  hf.comp (measurable_id.prodMk ((begin_meas D).comp measurable_snd))

theorem cancel (μ : Measure Space) [SFinite μ] (ρ : Measure S) (s : ℝ) (hk : Continuous k)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (hD : 0 ≤ D) (T : ℝ) :
    (∫⁻ d, roll D T (jumps μ s k A) d ∂ρ.prod (reference T)) ≤
      ∫⁻ d, start D (values μ s k A) d ∂ρ.prod (reference T) := by
  have hj := roll_meas D T (jumps_meas μ s hk ha)
  have hv := start_meas D (values_meas μ s hk ha)
  rw [lintegral_prod _ hj.aemeasurable,lintegral_prod _ hv.aemeasurable]
  apply lintegral_mono
  intro z
  refine le_trans ?_ (arrivals hD T (F := fun r => start D (values μ s k A) (z,r))
    (hv.comp measurable_prodMk_left))
  apply lintegral_mono_ae
  filter_upwards [reference_good T] with r hr
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (same_price μ s k ha z hr ht).le

theorem obey (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (hb : Link.capped A) (d : S × Record) : Limited (A d) := by
  obtain ⟨n,hn⟩ := hb
  exact ⟨(Canonical.policy A ha).section d,n,hn d⟩

omit [SFinite μ] in
theorem small (T : ℝ) (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (hb : Link.capped A) (h : ∀ u ∈ Icc D T, Certified μ s e k l u) (d : S × Record) :
    roll D T (jumps μ s k A) d ≤ capital e * roll D T (losses μ A) d := by
  rw [roll,roll,←lintegral_const_mul' _ _ (show capital e ≠ ∞ from ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact click_le (h u ⟨(le_begin d.2 D).trans hu.1.le,hu.2⟩) (obey ha hb d) _

end CountingBounds.Arrival
end
