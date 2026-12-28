module

public import CountingBounds.Paper.Raw

@[expose] public section

/-!
# Disintegrating an ordered record at its last time

With no positive cutoff every nonempty record is obtained exactly once.
The empty record contributes a single atom of mass one.
-/

noncomputable section
namespace CountingBounds.Paper
open Set MeasureTheory Hidden Hidden.Points Arrival
open scoped ENNReal Classical

variable {T t : ℝ} {r : Record}

theorem put_iff :
    Good T (put r t) ↔ Good T r ∧ t ∈ Ioc (last r) T := by
  constructor
  · change Ordered 0 T (Fin.snoc (α := fun _ => ℝ) r.2 t) → _
    rintro ⟨ho,hs⟩
    have ht : t ∈ Ioc 0 T := by simpa using hs (Fin.last r.1)
    have hl : ∀ i, r.2 i < t := fun i => by simpa using ho (Fin.castSucc_lt_last i)
    refine ⟨⟨fun i j hij => by simpa using ho (Fin.castSucc_lt_castSucc_iff.mpr hij),
      fun i => by simpa using hs i.castSucc⟩, ?_,ht.2⟩
    rcases r with ⟨_|n,x⟩
    · exact ht.1
    exact hl (Fin.last n)
  · rintro ⟨hr,ht⟩
    exact put_good (le_refl 0) hr (by rwa [beginAt,max_eq_right (last_pos hr)])

theorem put_meas : Measurable (fun p : ℝ × Record => put p.2 p.1) := by
  apply by_length_right
  intro n
  apply (stamp_meas (n+1)).comp (f := fun p : ℝ × (Fin n → ℝ) => Fin.snoc p.2 p.1)
  apply Measurable.of_eval
  intro i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩|rfl
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_snd
  simp only [Fin.snoc_last]
  exact measurable_fst

variable {G : Record → ℝ≥0∞}

theorem simplex_last (T : ℝ) (hg : Measurable G) (n : ℕ) :
    (∫⁻ x in {x : Fin (n+1) → ℝ | Ordered 0 T x}, G (stamp (n+1) x)) =
      ∫⁻ y in {y : Fin n → ℝ | Ordered 0 T y},
        ∫⁻ t in Ioc (last (stamp n y)) T, G (put (stamp n y) t) := by
  rw [←lintegral_indicator (ordered_meas 0 T (n+1)).setOf,
    ←lintegral_indicator (ordered_meas 0 T n).setOf,
    Arrival.expand (g := {x : Fin (n+1) → ℝ | Ordered 0 T x}.indicator
      (fun x => G (stamp (n+1) x)))
      ((hg.comp (stamp_meas _)).indicator (ordered_meas 0 T _).setOf)]
  refine lintegral_congr fun y => ?_
  by_cases h : Ordered 0 T y
  · rw [indicator_of_mem h,←lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    have he : Ordered 0 T (Fin.snoc (α := fun _ => ℝ) y t) ↔ t ∈ Ioc (last (stamp n y)) T :=
      (put_iff (r := stamp n y)).trans (and_iff_right h)
    simp only [indicator_apply,mem_ofPred_eq,he]
    rfl
  rw [indicator_of_notMem h]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun t => ?_)
  exact indicator_of_notMem
    (fun h' => h ((put_iff (r := stamp n y) (t := t)).mp h').1) _

theorem reference_last (T : ℝ) (hg : Measurable G) :
    (∫⁻ r, G r ∂reference T) = G (stamp 0 Fin.elim0) +
      ∫⁻ r, ∫⁻ t in Ioc (last r) T, G (put r t) ∂volume ∂reference T := by
  rw [reference_integral,reference_integral,tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · have he : {x : Fin 0 → ℝ | Ordered 0 T x} = univ := by simp [Ordered,StrictMono]
    rw [he,Measure.restrict_univ]
    simp only [show (fun x : Fin 0 → ℝ => G (stamp 0 x)) = fun _ => G (stamp 0 Fin.elim0)
        by ext1 x; rw [Subsingleton.elim x Fin.elim0],
      lintegral_const,volume_pi,Measure.pi_univ,Finset.univ_eq_empty,
      Finset.prod_empty,mul_one]
  exact tsum_congr (simplex_last T hg)

end CountingBounds.Paper
end

/-!
# Cancellation of the initial value of a nonempty record

The initial value is the jump from its parent. Predictability identifies
the mass after each such jump with the loss just before it.
-/

noncomputable section
namespace CountingBounds.Paper
open Set MeasureTheory Hidden Hidden.Drivers Arrival Records
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {T : ℝ}
  {F : S × Record → ℝ → ℝ≥0∞} {A : S × Record → ℝ → Plane}

def opening (F : S × Record → ℝ → ℝ≥0∞) (d : S × Record) := F d (last d.2)

def onHit (F : S × Record → ℝ → ℝ≥0∞) (d : S × Record) (t : ℝ) :=
  F (d.1,put d.2 t) t

theorem opening_meas (hf : Measurable (Function.uncurry F)) :
    Measurable (opening F) :=
  hf.comp (measurable_id.prodMk (last_meas.comp measurable_snd))

theorem onHit_meas (hf : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (onHit F)) :=
  hf.comp ((measurable_fst.fst.prodMk
    (put_meas.comp (measurable_snd.prodMk measurable_fst.snd))).prodMk measurable_snd)

theorem opening_integral (ρ : Measure S) (T : ℝ) (hf : Measurable (Function.uncurry F)) :
    (∫⁻ d, opening F d ∂ρ.prod (reference T)) =
      (∫⁻ z, F (z,stamp 0 Fin.elim0) 0 ∂ρ) +
        ∫⁻ d, roll 0 T (onHit F) d ∂ρ.prod (reference T) := by
  have h₀ : Measurable fun z => F (z,stamp 0 Fin.elim0) 0 :=
    hf.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  rw [lintegral_prod _ (opening_meas hf).aemeasurable,
    lintegral_prod _ (roll_meas 0 T (onHit_meas hf)).aemeasurable,
    ←lintegral_add_left h₀]
  refine lintegral_congr fun z => ?_
  rw [reference_last T (G := fun r => opening F (z,r))
    ((opening_meas hf).comp measurable_prodMk_left)]
  refine congrArg (_ + ·) (lintegral_congr_ae ?_)
  filter_upwards [reference_good T] with r hr
  simp only [roll,beginAt,max_eq_right (last_pos hr),opening,last_put,onHit]

theorem onHit_le (μ : Measure Space)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (hF : ∀ d : S × Record, Good T d.2 → d.2.1 ≠ 0 →
      F d (last d.2) ≤ rawStocks μ A d (last d.2))
    (d : S × Record) (hr : Good T d.2) :
    roll 0 T (onHit F) d ≤ roll 0 T (rawLosses μ A) d := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h := hF (d.1,put d.2 t) (put_good (le_refl 0) hr ht) (Nat.succ_ne_zero _)
  simp only [last_put,rawStocks,rawMass,raw_same_weight ha d.1 (fun i => (later hr ht i).le)] at h
  exact h

end CountingBounds.Paper
end

/-!
# Summing the integrated inequality over the ordered reference measure

All quantities are nonnegative. Only the entry common to both sides needs to
be finite, and its total is bounded by the expected number of observations.
-/

noncomputable section
namespace CountingBounds.Paper
open Set MeasureTheory Hidden Arrival
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
  {T : ℝ} {F X L E : S × Record → ℝ → ℝ≥0∞} {D β : ℝ≥0∞}

theorem tally_record (hf : Measurable (Function.uncurry F))
    (hl : Measurable (Function.uncurry L)) (d : S × Record) (hd : Good T d.2)
    (h : (∫⁻ t in Ioc (last d.2) T, onHit F d t + X d t) ≤
      F d (last d.2) + ∫⁻ t in Ioc (last d.2) T, D * L d t + E d t) :
    roll 0 T (onHit F) d + roll 0 T X d ≤
      opening F d + (D * roll 0 T L d + roll 0 T E d) := by
  have hj : Measurable (onHit F d) := (onHit_meas hf).comp measurable_prodMk_left
  have hr : Measurable (L d) := hl.comp measurable_prodMk_left
  have hdL : Measurable fun t => D * L d t := measurable_const.mul hr
  rw [lintegral_add_left hj,lintegral_add_left hdL,
    lintegral_const_mul D hr] at h
  simpa only [roll,beginAt,max_eq_right (last_pos hd),opening] using h

theorem tally_sum (hf : Measurable (Function.uncurry F))
    (hl : Measurable (Function.uncurry L))
    (hβ : ∀ d : S × Record, d.2.1 = 0 → F d 0 ≤ β)
    (hj : ∀ d : S × Record, Good T d.2 → roll 0 T (onHit F) d ≤ roll 0 T L d)
    (hi : (∫⁻ d, roll 0 T L d ∂ρ.prod (reference T)) ≠ ∞)
    (h : ∀ d : S × Record, Good T d.2 →
      (∫⁻ t in Ioc (last d.2) T, onHit F d t + X d t) ≤
        F d (last d.2) + ∫⁻ t in Ioc (last d.2) T, D * L d t + E d t) :
    (∫⁻ d, roll 0 T X d ∂ρ.prod (reference T)) ≤
      β + (D * (∫⁻ d, roll 0 T L d ∂ρ.prod (reference T)) +
        ∫⁻ d, roll 0 T E d ∂ρ.prod (reference T)) := by
  let ν := ρ.prod (reference T)
  have hg : ∀ᵐ d ∂ν, Good T d.2 :=
    Measure.quasiMeasurePreserving_snd.ae (reference_good T)
  have hj' : (∫⁻ d, roll 0 T (onHit F) d ∂ν) ≠ ∞ :=
    ne_top_of_le_ne_top hi (lintegral_mono_ae (hg.mono hj))
  have h₀ : (∫⁻ z, F (z,stamp 0 Fin.elim0) 0 ∂ρ) ≤ β := by
    refine le_trans (lintegral_mono (g := fun _ => β) fun z => hβ (z,stamp 0 Fin.elim0) rfl) ?_
    rw [lintegral_const,measure_univ,mul_one]
  have hs := lintegral_mono_ae (hg.mono fun d hd => tally_record hf hl d hd (h d hd))
  have hL := roll_meas 0 T hl
  have hdL : Measurable fun d => D * roll 0 T L d := measurable_const.mul hL
  rw [lintegral_add_left (roll_meas 0 T (onHit_meas hf)),
    lintegral_add_left (opening_meas hf),lintegral_add_left hdL,
    lintegral_const_mul D hL,opening_integral ρ T hf,add_comm _ (∫⁻ d, roll 0 T (onHit F) d ∂ν),
    add_assoc] at hs
  exact (ENNReal.le_of_add_le_add_left hj' hs).trans (add_le_add h₀ le_rfl)

end CountingBounds.Paper
end

/-!
# From the single-record inequality to a deterministic bound

The seed is integrated with its own law throughout. At time t the reference
density of the prefix has total mass one. Its loss integrates to the exact
expected count on the entire window.
-/

noncomputable section
namespace CountingBounds.Paper
open Set MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Records
open Early Arrival
open Trim (trialLaw)
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {T b : ℝ} {A : S × Record → ℝ → Plane}
    {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
    {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}

theorem weighted_roll {X : S × Record → ℝ → ℝ≥0∞} {w : ℝ → ℝ≥0∞}
    (hm : Measurable (Function.uncurry X)) (hw : Measurable w)
    (h : ∀ t ∈ Ioc 0 T, (∫⁻ d, X d t ∂ρ.prod (reference t)) = 1) :
    (∫⁻ d, roll 0 T (fun d t => w t * X d t) d ∂ρ.prod (reference T)) =
      ∫⁻ t in Ioc 0 T, w t := by
  rw [timeline ρ (le_refl 0) T (F := fun d t => w t * X d t)
    ((hw.comp measurable_snd).mul hm)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hs : Measurable fun d => X d t := hm.comp measurable_prodMk_right
  rw [lintegral_const_mul _ hs,h t ht,mul_one]

theorem weighted_stocks (hw : IsBrownianReal coord W) (hn : Raw P N)
    (h : counted (trialLaw (model W b y) ρ P) N T A Y)
    {w : ℝ → ℝ≥0∞} (hw₀ : Measurable w) :
    (∫⁻ d, roll 0 T (fun d t => w t * rawStocks (model W b y) A d t) d
      ∂ρ.prod (reference T)) = ∫⁻ t in Ioc 0 T, w t := by
  refine weighted_roll (rawStocks_meas _ h.1) hw₀ fun t ht => ?_
  obtain ⟨_,hg,_⟩ := prefix_counted hn ht.2 h
  exact raw_normalized hw hn hg

theorem total_losses (hw : IsBrownianReal coord W) (hn : Raw P N)
    (h : counted (trialLaw (model W b y) ρ P) N T A Y) :
    (∫⁻ d, roll 0 T (rawLosses (model W b y) A) d ∂ρ.prod (reference T)) =
      cost (trialLaw (model W b y) ρ P) Y := by
  rw [timeline ρ (le_refl 0) T (rawLosses_meas _ h.1)]
  refine Eq.trans ?_ (Compensation.count hn h.1 h.2.1 h.2.2).symm
  refine Eq.trans ?_ (lintegral_lintegral_swap (f := Link.observed Link.loss A Y)
    ((show Measurable _ from Link.loss_joint h.1 h.2.1).aemeasurable)).symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact raw_actual_earlier hw hn ht.2 h

theorem tally (hw : IsBrownianReal coord W) (hn : Raw P N) (hT : 0 ≤ T)
    (h : allowed (trialLaw (model W b y) ρ P) N T A Y)
    {F : S × Record → ℝ → ℝ≥0∞} {w e : ℝ → ℝ≥0∞} {D β : ℝ≥0∞}
    (hf : Measurable (Function.uncurry F)) (hw₀ : Measurable w) (he : Measurable e)
    (hβ : ∀ d : S × Record, d.2.1 = 0 → F d 0 ≤ β)
    (hF : ∀ d : S × Record, Good T d.2 → d.2.1 ≠ 0 →
      F d (last d.2) ≤ rawStocks (model W b y) A d (last d.2))
    (h₁₁ : ∀ d : S × Record, Good T d.2 →
      (∫⁻ t in Ioc (last d.2) T, F (d.1,put d.2 t) t + w t * rawStocks (model W b y) A d t) ≤
        F d (last d.2) + ∫⁻ t in Ioc (last d.2) T,
          D * rawLosses (model W b y) A d t + e t * rawStocks (model W b y) A d t) :
    (∫⁻ t in Ioc 0 T, w t) ≤
      β + (D * cost (trialLaw (model W b y) ρ P) Y + ∫⁻ t in Ioc 0 T, e t) := by
  rcases hT.eq_or_lt with h₀|_
  · subst T
    simp
  have hp := counted_of_allowed h
  have hl := total_losses hw hn hp
  rw [←weighted_stocks hw hn hp hw₀,←weighted_stocks hw hn hp he,←hl]
  exact tally_sum hf (rawLosses_meas _ h.1) hβ (onHit_le _ h.1 hF)
    (hl.trans_ne h.2.2.2) h₁₁

end CountingBounds.Paper
end
