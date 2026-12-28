module

public import CountingBounds.Evolution.Mass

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

theorem last_put (r : Record) (t : ℝ) : last (put r t) = t :=
  Fin.snoc_last (α := fun _ : Fin (r.1+1) => ℝ) t r.2

theorem past_last (h : Good T r) (i : Fin r.1) : r.2 i ≤ last r := by
  obtain ⟨_|n,x⟩ := r
  · exact Fin.elim0 i
  exact h.1.monotone (Fin.le_last _)

theorem last_pos (h : Good T r) : 0 ≤ last r := by
  obtain ⟨_|n,x⟩ := r
  · exact le_rfl
  exact (h.2 (Fin.last n)).1.le

theorem last_le (hT : 0 ≤ T) (h : Good T r) : last r ≤ T := by
  obtain ⟨_|n,x⟩ := r
  · exact hT
  exact (h.2 (Fin.last n)).2

theorem past_begin (h : Good T r) (D : ℝ) (i : Fin r.1) : r.2 i ≤ beginAt D r :=
  (past_last h i).trans (le_max_right _ _)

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

abbrev Entry (S : Type*) := (S × Record) × ℝ

theorem input (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    Measurable (Function.uncurry (fun z : Entry S × Space => A z.1.1)) :=
  (ha.mono Canonical.predictable_le le_rfl).comp
    (measurable_fst.fst.fst.prodMk measurable_snd)

end CountingBounds.Arrival
end
