module

public import Mathlib.Probability.Kernel.CondDistrib
public import CountingBounds.Model.Times
public import Mathlib.Topology.Sion
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

/-!
# Disintegration under a reference density

A generic calculation, independent of the signal or point process.
The posterior used below is Mathlib's conditional distribution. On
null data its pointwise values are immaterial.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

open ProbabilityTheory Set
open scoped ProbabilityTheory Classical

namespace Bayes
variable {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
  {μ : Measure Ω} {ν : Measure D} {P : Measure E}
  {Z : Ω → Plane} {X : E → Plane} {Y : E → D} {L : D × Ω → ℝ≥0∞}

/-- Density identity for rectangles of data and terminal position. -/
def Joint (P : Measure E) (Y : E → D) (X : E → Plane) (ν : Measure D)
    (μ : Measure Ω) (Z : Ω → Plane) (L : D × Ω → ℝ≥0∞) : Prop :=
  ∀ s t, MeasurableSet s → MeasurableSet t →
    P {x | Y x ∈ s ∧ X x ∈ t} =
      ∫⁻ d in s, ∫⁻ ω in Z ⁻¹' t, L (d,ω) ∂μ ∂ν

def evidence (μ : Measure Ω) (L : D × Ω → ℝ≥0∞) (d : D) := ∫⁻ ω, L (d,ω) ∂μ

theorem Joint.marginal (h : Joint P Y X ν μ Z L) (hy : Measurable Y) :
    P.map Y = ν.withDensity (evidence μ L) := by
  ext s hs
  rw [Measure.map_apply hy hs, withDensity_apply _ hs]
  simpa only [mem_univ, and_true, preimage_univ, Measure.restrict_univ, evidence,
    Set.preimage, ofPred_true] using h s univ hs MeasurableSet.univ

def unnorm (μ : Measure Ω) (Z : Ω → Plane) (L : D × Ω → ℝ≥0∞) (d : D) :=
  (μ.withDensity (fun ω => L (d,ω))).map Z

omit [MeasurableSpace D] in
theorem unnorm_apply (hz : Measurable Z) (d : D) {s : Set Plane} (hs : MeasurableSet s) :
    unnorm μ Z L d s = ∫⁻ ω in Z ⁻¹' s, L (d,ω) ∂μ := by
  rw [unnorm, Measure.map_apply hz hs, withDensity_apply _ (hz hs)]

omit [MeasurableSpace D] in
theorem unnorm_univ (hz : Measurable Z) (d : D) :
    unnorm μ Z L d univ = evidence μ L d := by
  rw [unnorm_apply hz d MeasurableSet.univ, preimage_univ, Measure.restrict_univ, evidence]

variable [SFinite μ]

theorem evidence_meas (μ : Measure Ω) [SFinite μ] (hl : Measurable L) :
    Measurable (evidence μ L) := hl.lintegral_prod_right'

def posterior (μ : Measure Ω) [SFinite μ] (hz : Measurable Z) (hl : Measurable L) :
    Kernel D Plane where
  toFun d := if evidence μ L d ≠ 0 ∧ evidence μ L d ≠ ∞ then
    (evidence μ L d)⁻¹ • unnorm μ Z L d else Measure.dirac 0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hm := evidence_meas μ hl
    have hu : Measurable (fun d => unnorm μ Z L d s) := by
      simp_rw [unnorm_apply hz _ hs]
      exact hl.lintegral_prod_right'
    have he : Measurable (fun d => if evidence μ L d ≠ 0 ∧ evidence μ L d ≠ ∞ then
        (evidence μ L d)⁻¹ * unnorm μ Z L d s else Measure.dirac (0 : Plane) s) :=
      Measurable.ite (((hm.eq_const 0).not.and (hm.eq_const ∞).not).setOf)
        (hm.inv.mul hu) measurable_const
    convert he using 1
    ext1 d
    split <;> rfl

instance (hz : Measurable Z) (hl : Measurable L) :
    IsMarkovKernel (posterior μ hz hl) := by
  constructor
  intro d
  constructor
  change (if evidence μ L d ≠ 0 ∧ evidence μ L d ≠ ∞ then
    (evidence μ L d)⁻¹ • unnorm μ Z L d else Measure.dirac 0) univ = 1
  split
  next h =>
    rw [smul_apply,smul_eq_mul,unnorm_univ hz,ENNReal.inv_mul_cancel h.1 h.2]
  · exact measure_univ

variable [IsFiniteMeasure P]

theorem Joint.finite (h : Joint P Y X ν μ Z L) (hl : Measurable L) :
    ∀ᵐ d ∂ν, evidence μ L d < ∞ := by
  apply ae_lt_top (evidence_meas μ hl)
  have he := h univ univ MeasurableSet.univ MeasurableSet.univ
  simp only [preimage_univ, Measure.restrict_univ] at he
  unfold evidence
  rw [← he]
  exact measure_ne_top _ _

theorem Joint.conditional (h : Joint P Y X ν μ Z L) (hy : Measurable Y)
    (hx : Measurable X) (hz : Measurable Z) (hl : Measurable L) :
    ⇑(condDistrib X Y P) =ᵐ[P.map Y] ⇑(posterior μ hz hl) := by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hy hx
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.map_apply (hy.prodMk hx) (hs.prod ht), Measure.compProd_apply_prod hs ht,
    h.marginal hy, setLIntegral_withDensity_eq_setLIntegral_mul _ (evidence_meas μ hl)
      ((posterior μ hz hl).measurable_coe ht) hs]
  refine (h s t hs ht).trans ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (h.finite hl)] with d hd
  rw [← unnorm_apply hz d ht]
  change unnorm μ Z L d t = evidence μ L d * (posterior μ hz hl d) t
  by_cases h0 : evidence μ L d = 0
  · rw [h0,zero_mul]
    exact nonpos_iff_eq_zero.mp ((measure_mono (subset_univ t)).trans_eq
      ((unnorm_univ hz d).trans h0))
  have he : posterior μ hz hl d = (evidence μ L d)⁻¹ • unnorm μ Z L d := ite_eq_left ⟨h0,hd.ne⟩
  rw [he,smul_apply,smul_eq_mul,← mul_assoc, ENNReal.mul_inv_cancel h0 hd.ne,one_mul]

/-- A genuine a.e. identity. In particular, the evidence is neither zero nor infinite. -/
theorem Joint.bayes (h : Joint P Y X ν μ Z L) (hy : Measurable Y)
    (hx : Measurable X) (hz : Measurable Z) (hl : Measurable L) :
    ∀ᵐ d ∂P.map Y, evidence μ L d ≠ 0 ∧ evidence μ L d < ∞ ∧
      condDistrib X Y P d = (evidence μ L d)⁻¹ • unnorm μ Z L d := by
  have hp : ∀ᵐ d ∂P.map Y, evidence μ L d ≠ 0 ∧ evidence μ L d < ∞ := by
    rw [h.marginal hy, ae_withDensity_iff (evidence_meas μ hl)]
    exact (h.finite hl).mono fun _ hf h0 => ⟨h0,hf⟩
  filter_upwards [hp,h.conditional hy hx hz hl] with d hd he
  exact ⟨hd.1,hd.2,he.trans (ite_eq_left ⟨hd.1,hd.2.ne⟩)⟩

end Bayes

end CountingBounds.Hidden
end

/-!
# The observation law for a randomised feedback loop

The reference variables are seed and time record. All joint and
conditional laws below are consequences of the primitive model.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Set Points ProbabilityTheory
open scoped Classical

variable {Ω S Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Γ]
  {μ : Measure Ω} {ρ : Measure S} {P : Measure Γ} {T : ℝ}
  {N : Γ → Measure Plane} {B : Brownian μ} {a : Policy S}

/-- The signal, controller's seed and raw Poisson driver are independent. -/
abbrev trials (μ : Measure Ω) (ρ : Measure S) (P : Measure Γ) := μ.prod (ρ.prod P)

/-- The permitted feedback has a measurable nonexplosive closed-loop
solution. No distributional information about that solution is required. -/
structure Loop (B : Brownian μ) (a : Policy S) (ρ : Measure S)
    (P : Measure Γ) (N : Γ → Measure Plane) (T : ℝ) where
  times : Ω × S × Γ → Record
  read : Measurable times
  solve : ∀ᵐ x ∂trials μ ρ P, ∃ (m : ℕ) (z : Tuple m),
    IsRecord T (gate T (B.intensity a x.1 x.2.1)) (N x.2.2) z ∧ times x = record z

namespace Loop
variable (H : Loop B a ρ P N T)

/-- All information available at the deterministic horizon. -/
def data (x : Ω × S × Γ) : S × Record := (x.2.1,H.times x)

@[fun_prop] theorem data_meas : Measurable H.data :=
  measurable_snd.fst.prodMk H.read

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]

theorem tests (hp : UnitPoisson P N) {F : (S × Record) × Ω → ℝ≥0∞}
    (hf : Measurable F) (hb : ∀ x, F x ≤ 1) :
    (∫⁻ x, F (H.data x,x.1) ∂trials μ ρ P) =
      ∫⁻ d, ∫⁻ ω, F (d,ω) * B.like a T (d,ω) ∂μ ∂ρ.prod (reference T) := by
  have hg := hf.mul (B.like_meas a T)
  have hm := hf.comp (H.data_meas.prodMk measurable_fst)
  refine (lintegral_prod _ hm.aemeasurable).trans ?_
  refine Eq.trans ?_ (lintegral_prod (μ := ρ.prod (reference T)) (ν := μ) _
    hg.aemeasurable)
  rw [lintegral_prod_symm _ hg.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod H.solve] with ω hω
  refine (lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable).trans ?_
  refine Eq.trans ?_ (lintegral_prod _ (hg.comp
    (measurable_id.prodMk (measurable_const (a := ω)))).aemeasurable).symm
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hω] with s hs
  exact record_law (f := fun r => F ((s,r),ω)) (Y := fun γ => H.times (ω,s,γ))
    hp (B.intensity_meas a ω s) (B.gate_causal a T ω s)
    (H.read.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) hs
    (hf.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)) (fun _ => hb _)

theorem joint (hp : UnitPoisson P N) :
    Bayes.Joint (trials μ ρ P) H.data (fun x => B.Z T x.1) (ρ.prod (reference T))
      μ (B.Z T) (B.like a T) := by
  intro s t hs ht
  let E := s ×ˢ (B.Z T ⁻¹' t)
  have he : MeasurableSet E := hs.prod (B.eval T ht)
  have h := H.tests (F := E.indicator (fun _ => 1)) hp (measurable_const.indicator he)
    (fun x => by simp only [Set.indicator_apply]; split <;> simp)
  have hf : (fun x => E.indicator (fun _ => (1 : ℝ≥0∞)) (H.data x,x.1)) =
      {x | H.data x ∈ s ∧ B.Z T x.1 ∈ t}.indicator (fun _ => 1) := by
    ext1 x
    simp only [E,Set.indicator_apply,mem_prod,mem_preimage,mem_ofPred_eq]
  rw [hf,lintegral_indicator_const (show MeasurableSet {x | H.data x ∈ s ∧ B.Z T x.1 ∈ t}
    from (H.data_meas.prodMk measurable_fst) he),one_mul] at h
  refine h.trans ?_
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro d
  by_cases hd : d ∈ s
  · rw [indicator_of_mem hd,← lintegral_indicator (B.eval T ht)]
    apply lintegral_congr
    intro ω
    simp only [E,Set.indicator_apply,mem_prod,hd,true_and]
    split <;> simp
  · simp [E,hd]

abbrev law := (trials μ ρ P).map H.data

def post := condDistrib (fun x : Ω × S × Γ => B.Z T x.1) H.data (trials μ ρ P)

theorem posterior (hp : UnitPoisson P N) :
    ∀ᵐ d ∂H.law, Bayes.evidence μ (B.like a T) d ≠ 0 ∧
      Bayes.evidence μ (B.like a T) d < ∞ ∧
      H.post d = (Bayes.evidence μ (B.like a T) d)⁻¹ •
        Bayes.unnorm μ (B.Z T) (B.like a T) d :=
  (H.joint hp).bayes H.data_meas ((B.eval T).comp measurable_fst) (B.eval T)
    (B.like_meas a T)

end Loop

end CountingBounds.Hidden
end

/-!
# From the predictable sigma algebra of the counting record to strict causality
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Set Points

namespace Canonical
variable {S : Type*} [MeasurableSpace S]

/-- Information through u consists of the seed and hits in Borel subsets
of the observed time axis up to and including u. -/
@[instance_reducible] def history (S : Type*) [MeasurableSpace S] (u : ℝ) : MeasurableSpace (S × Record) :=
  MeasurableSpace.generateFrom {C | (∃ V : Set S, MeasurableSet V ∧ C = Prod.fst ⁻¹' V) ∨
    (∃ U : Set ℝ, MeasurableSet U ∧ U ⊆ Iic u ∧
      C = {d | ∃ i, d.2.2 i ∈ U})}

/-- C × (u,∞) gives the usual predictable rectangles by differences.
The real time axis allows a seed known before time zero. -/
@[instance_reducible] def predictable (S : Type*) [MeasurableSpace S] : MeasurableSpace ((S × Record) × ℝ) :=
  MeasurableSpace.generateFrom {E | ∃ (u : ℝ) (C : Set (S × Record)),
    MeasurableSet[history S u] C ∧ E = C ×ˢ Ioi u}

theorem history_le (u : ℝ) : history S u ≤ (inferInstance : MeasurableSpace (S × Record)) := by
  apply MeasurableSpace.generateFrom_le
  rintro C (⟨V,hV,rfl⟩|⟨U,hU,_,rfl⟩)
  · exact measurable_fst hV
  apply measurableSet_setOfPred.mpr
  apply by_length_right
  intro n
  exact Measurable.exists fun i : Fin n =>
    measurableSet_setOfPred.mp (((measurable_pi_apply i).comp measurable_snd) hU)

theorem predictable_le : predictable S ≤ (inferInstance : MeasurableSpace ((S × Record) × ℝ)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨u,C,hC,rfl⟩
  exact (show MeasurableSet C from history_le u C hC).prod measurableSet_Ioi

theorem agree {X : Type*} {G : Set (Set X)} {x y : X}
    (h : ∀ C ∈ G, x ∈ C ↔ y ∈ C)
    {D : Set X} (hd : MeasurableSet[MeasurableSpace.generateFrom G] D) :
    x ∈ D ↔ y ∈ D := by
  refine MeasurableSpace.generateFrom_induction G (fun E _ => x ∈ E ↔ y ∈ E)
    (fun C hc _ => h C hc) (by simp) ?_ ?_ D hd
  · exact fun _ _ he => not_congr he
  · intro f _ hf
    rw [mem_iUnion,mem_iUnion]
    exact exists_congr hf

theorem history_agree (s : S) {r r' : Record} {u t : ℝ} (ht : u < t) (h : Past r r' t)
    {C : Set (S × Record)} (hc : MeasurableSet[history S u] C) :
    (s,r) ∈ C ↔ (s,r') ∈ C := by
  refine agree ?_ hc
  rintro _ (⟨V,_,rfl⟩|⟨U,_,hu,rfl⟩)
  · exact Iff.rfl
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (h _ (lt_of_le_of_lt (hu hi) ht)).mp ⟨i,rfl⟩
    exact ⟨j,hj ▸ hi⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := (h _ (lt_of_le_of_lt (hu hj) ht)).mpr ⟨j,rfl⟩
    exact ⟨i,hi ▸ hj⟩

theorem strict_past {A : S × Record → ℝ → Plane}
    (ha : Measurable[predictable S] (Function.uncurry A)) (s : S) (r r' : Record)
    (t : ℝ) (h : Past r r' t) : A (s,r) t = A (s,r') t := by
  have hm := ha (measurableSet_singleton (A (s,r') t))
  have he : ((s,r),t) ∈ Function.uncurry A ⁻¹' {A (s,r') t} ↔
      ((s,r'),t) ∈ Function.uncurry A ⁻¹' {A (s,r') t} := by
    refine agree ?_ hm
    rintro _ ⟨u,C,hc,rfl⟩
    change ((s,r) ∈ C ∧ u < t) ↔ ((s,r') ∈ C ∧ u < t)
    by_cases hu : u < t
    · rw [history_agree s hu h hc]
    · simp [hu]
  exact he.mpr rfl

/-- No extra joint Borel or causal premise. -/
def policy (A : S × Record → ℝ → Plane)
    (ha : Measurable[predictable S] (Function.uncurry A)) : Policy S :=
  ⟨A,ha.mono predictable_le le_rfl, strict_past ha⟩

end Canonical

end CountingBounds.Hidden
end

/-!
# A common locally finite version from independent Poisson counts
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} {N : Γ → Measure Plane}

theorem contained {D : Set Plane} (hb : Bornology.IsBounded D) (hq : D ⊆ quadrant) :
    ∃ k : ℕ, D ⊆ box k k := by
  obtain ⟨r,hr⟩ := hb.subset_closedBall (0:Plane)
  obtain ⟨k,hk⟩ := exists_nat_gt r
  refine ⟨k,fun x hx => ?_⟩
  have he := Metric.mem_closedBall.mp (hr hx)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero] at he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (he.trans hk.le)
  exact ⟨⟨(hq hx).1,(le_abs_self _).trans h₁⟩,⟨(hq hx).2,(le_abs_self _).trans h₂⟩⟩

def regular (N : Γ → Measure Plane) (γ : Γ) :=
  ∀ k : ℕ, integer (N γ (box k k)) ∧ ∀ s : ℚ, integer (N γ (ray s ∩ box k k))

def version (N : Γ → Measure Plane) (γ : Γ) := if regular N γ then N γ else 0

omit [MeasurableSpace Γ] in
theorem version_list {D : Set Plane} (hm : MeasurableSet D)
    (hb : Bornology.IsBounded D) (hq : D ⊆ quadrant) (γ : Γ) :
    Listed ((version N γ).restrict D) := by
  unfold version
  split
  next h =>
    obtain ⟨k,hk⟩ := contained hb hq
    obtain ⟨n,hn⟩ := (h k).1
    have he : Listed ((N γ).restrict (box k k)) := by
      apply integer_rays _ n
      · rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,hn]
      intro r
      rw [Measure.restrict_apply (ray_meas _)]
      exact (h k).2 r
    have hh := he.restrict hm
    rwa [Measure.restrict_restrict hm,inter_eq_left.mpr hk] at hh
  · exact ⟨0,0,by simp [atoms]⟩

namespace Raw
variable (h : Raw P N)
include h

theorem version_meas : Measurable (version N) := by
  have ho (D : Set Plane) (hm : MeasurableSet D) : Measurable (fun γ => integer (N γ D)) :=
    measurableSet_setOfPred.mp (integer_meas ((Measure.measurable_coe hm).comp h.read))
  exact Measurable.ite (measurableSet_setOfPred.mpr
    (Measurable.forall fun k : ℕ => (ho _ (box_meas k k)).and
      (Measurable.forall fun s : ℚ => ho _ ((ray_meas _).inter (box_meas k k))))) h.read measurable_const

theorem version_ae [IsProbabilityMeasure P] : version N =ᵐ[P] N := by
  have ha : ∀ᵐ γ ∂P, regular N γ := by
    apply ae_all_iff.mpr
    intro k
    refine (h.integer_ae (box_meas k k) (box_bound _ _) (box_pos _ _)).and ?_
    apply ae_all_iff.mpr
    intro r
    exact h.integer_ae ((ray_meas _).inter (box_meas k k))
      ((box_bound _ _).subset inter_subset_right) (inter_subset_right.trans (box_pos _ _))
  exact ha.mono fun _ hγ => ite_eq_left hγ

/-- One simultaneous modification suffices for every bounded Borel window,
including windows chosen later as a function of the path. -/
theorem scattered [IsProbabilityMeasure P] : Scattered P (version N) := by
  constructor
  · intro D hm hb hq
    apply enumerate _ (version_list hm hb hq)
    intro s hs
    simp_rw [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter hm)).comp h.version_meas
  · intro ι _ S hm hb hq hd k
    rw [← h.counts ι S hm hb hq hd k]
    apply measure_congr
    filter_upwards [h.version_ae] with γ he
    simp [he]

end Raw

end Points

end CountingBounds.Hidden
end

/-!
# Independent Poisson counts imply no simultaneous timestamps
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

def slot (t : ℝ) : Set Plane := Prod.fst ⁻¹' {t}

theorem slot_meas (t : ℝ) : MeasurableSet (slot t) :=
  measurable_fst (measurableSet_singleton _)

theorem slot_null (t : ℝ) (D : Set Plane) : area.restrict D (slot t) = 0 := by
  have he : slot t = {t} ×ˢ (univ : Set ℝ) := by ext; simp [slot]
  apply le_antisymm _ bot_le
  refine (Measure.restrict_le_self _).trans ?_
  rw [he, area,Measure.prod_prod,measure_singleton,zero_mul]
  exact le_rfl

theorem iid_distinct_times (D : Set Plane) (n : ℕ) :
    ∀ᵐ z ∂iid (area.restrict D) n, Function.Injective (times z) := by
  let ν := area.restrict D
  cases n with
  | zero => exact ae_of_all _ fun _ _ _ _ => Subsingleton.elim _ _
  | succ n =>
    suffices h : ∀ᵐ z ∂iid ν (n+1), ∀ i j, i ≠ j → (z i).1 ≠ (z j).1 from
      h.mono fun _ hz _ _ he => by_contra fun hne => hz _ _ hne he
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    subst j
    have h : ∀ᵐ x ∂ν.prod (iid ν n), x.1.1 ≠ (x.2 k).1 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst.fst
        ((measurable_pi_apply k).comp measurable_snd).fst).compl).mpr
      apply ae_of_all
      intro x
      have h := measure_eq_zero_iff_ae_notMem.mp (slot_null x.1 D)
      exact ((Measure.quasiMeasurePreserving_eval (fun _ : Fin n => ν) k).ae h).mono
        fun _ he => Ne.symm he
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) i
    rw [← hp.map_eq] at h
    exact (ae_of_ae_map hp.measurable.aemeasurable h).mono fun _ h _ => h

def simple (μ : Measure Plane) := ∀ t, μ (slot t) ≤ 1

def onTime {n : ℕ} (τ : Fin n → ℝ) := ∑ i, Measure.dirac (τ i)

theorem onTime_mass {n : ℕ} (τ : Fin n → ℝ) : onTime τ univ = n := by
  simp [onTime]

theorem onTime_count {n : ℕ} (τ : Fin n → ℝ) (t : ℝ) :
    onTime τ {t} = (Finset.univ.filter fun i => τ i = t).card := by
  unfold onTime
  rw [_root_.sum_apply]
  simp only [Measure.dirac_apply,indicator_apply,mem_singleton_iff,Pi.one_apply]
  rw [Finset.sum_boole]

theorem onTime_inj {n : ℕ} (τ : Fin n → ℝ) :
    (∀ t, onTime τ {t} ≤ 1) ↔ Function.Injective τ := by
  simp_rw [onTime_count,Nat.cast_le_one,Finset.card_le_one]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · exact fun h i j he => h _ i he j rfl
  · exact fun h _ _ hi _ hj => h (hi.trans hj.symm)

theorem simple_atoms {n : ℕ} (z : Tuple n) : simple (atoms z) ↔ Function.Injective (times z) := by
  rw [← onTime_inj]
  have he (t : ℝ) : atoms z (slot t) = onTime (times z) {t} := by
    rw [atoms_apply,onTime_count]
    simp_rw [indicator_apply]
    rw [Finset.sum_boole]
    rfl
  simp_rw [simple, he]

theorem simple_meas (n : ℕ) : Measurable (fun z : Tuple n => simple (atoms z)) := by
  simp_rw [simple_atoms]
  apply Measurable.forall
  intro i
  apply Measurable.forall
  intro j
  have hm : Measurable fun z : Tuple n => times z i = times z j :=
    measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply i).fst
      (measurable_pi_apply j).fst)
  exact hm.imp measurable_const

variable {Γ : Type*} [MeasurableSpace Γ] {N : Γ → Measure Plane} {P : Measure Γ}

theorem UnitPoisson.simple (h : UnitPoisson P N) (T : ℝ) (k : ℕ) :
    ∀ᵐ γ ∂P, Points.simple ((N γ).restrict (box T k)) := by
  let F := fun μ => if Points.simple μ then (0:ℝ≥0∞) else 1
  obtain ⟨hm,he⟩ := h.law _ (box_meas T k) (box_bound _ _) (box_pos _ _) F
    (fun n => Measurable.ite (simple_meas n).setOf measurable_const measurable_const)
  have hz (n : ℕ) : (∫⁻ z : Tuple n, F (atoms z) ∂iid (area.restrict (box T k)) n) = 0 := by
    rw [← lintegral_zero (μ := iid (area.restrict (box T k)) n)]
    apply lintegral_congr_ae
    filter_upwards [iid_distinct_times (box T k) n] with z hz
    exact ite_eq_left ((simple_atoms z).mpr hz)
  simp only [average,hz,mul_zero,tsum_zero] at he
  filter_upwards [(lintegral_eq_zero_iff hm).mp he] with γ hγ
  simpa [F] using hγ

end Points

end CountingBounds.Hidden
end

/-!
# Replacing the Poisson driver by an almost surely equal version
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Points ProbabilityTheory
variable {Ω S Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Γ]
  {μ : Measure Ω} {ρ : Measure S} {P : Measure Γ} {T : ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure P]
  {N : Γ → Measure Plane} {B : Brownian μ} {a : Policy S}

namespace Loop
variable (H : Loop B a ρ P N T)

/-- The point driver changes only on a null set. The recorded times stay fixed. -/
def rebase (h : Raw P N) : Loop B a ρ P (version N) T where
  times := H.times
  read := H.read
  solve := by
    have ha : ∀ᵐ x ∂trials μ ρ P, version N x.2.2 = N x.2.2 :=
      Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_snd.ae h.version_ae)
    filter_upwards [ha,H.solve] with x he hx
    rwa [he]

end Loop

end CountingBounds.Hidden
end

/-!
# Lifting recorded times to atoms of the raw Poisson measure
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

variable {Γ : Type*} [MeasurableSpace Γ] {N : Γ → Measure Plane} {P : Measure Γ}
    {T : ℝ} {M : Measure Plane} {D : Set Plane}

/-- Simultaneously on all slots. D is arbitrary; it is allowed to depend on
the signal, the raw point measure and its own observed record. -/
theorem slot_union (h : D ⊆ strip T) (t : ℝ) :
    M (slot t ∩ D) = ⨆ k : ℕ, M ((slot t ∩ D) ∩ box T k) := by
  let S := slot t ∩ D
  have hi : (⋃ k, S ∩ box T k) = S := by
    ext p
    rw [mem_iUnion]
    exact ⟨fun ⟨_,hp⟩ => hp.1, fun hp => (eventually_box (h hp.2)).exists.imp fun _ hx => ⟨hp,hx⟩⟩
  have hm : Monotone (fun k => S ∩ box T k) :=
    fun _ _ hij => inter_subset_inter_right _ (box_mono T hij)
  exact (congrArg M hi.symm).trans hm.measure_iUnion

theorem slot_le (h : D ⊆ strip T)
    (hs : ∀ k : ℕ, simple (M.restrict (box T k))) (t : ℝ) :
    M (slot t ∩ D) ≤ 1 := by
  rw [slot_union h]
  apply iSup_le
  intro k
  have ht := hs k t
  rw [Measure.restrict_apply (slot_meas _)] at ht
  exact (measure_mono (inter_subset_inter_left _ inter_subset_left)).trans ht

theorem lift_point (h : D ⊆ strip T) (hm : MeasurableSet D)
    (hl : ∀ k : ℕ, Listed (M.restrict (box T k))) {t : ℝ}
    (ht : M (slot t ∩ D) = 1) :
    ∃ p, p.1 = t ∧ p ∈ D ∧ M {p} = 1 := by
  have hh : 0 < ⨆ k : ℕ, M ((slot t ∩ D) ∩ box T k) := by
    rw [← slot_union h,ht]
    exact zero_lt_one
  obtain ⟨k,hk⟩ := lt_iSup_iff.mp hh
  obtain ⟨l,z,hz⟩ := (hl k).restrict ((slot_meas t).inter hm)
  rw [Measure.restrict_restrict ((slot_meas t).inter hm)] at hz
  have he : M ((slot t ∩ D) ∩ box T k) = l := by
    rw [← Measure.restrict_apply_univ, hz, atoms_mass]
  have hle : (l:ℝ≥0∞) ≤ 1 := he ▸ (measure_mono inter_subset_left).trans_eq ht
  have h1 : l = 1 := by
    rw [he] at hk
    have hl : l ≤ 1 := Nat.cast_le_one.mp hle
    have hp : 0 < l := Nat.cast_pos.mp hk
    omega
  subst l
  obtain ⟨hin,_,hunit⟩ := (match_iff (z := z) (fun _ _ _ => Subsingleton.elim _ _) _ _).mp hz
  exact ⟨z 0,(hin 0).1.1,(hin 0).1.2,hunit 0⟩

theorem lift_times (hd : D ⊆ strip T) (hm : MeasurableSet D)
    (hl : ∀ k : ℕ, Listed (M.restrict (box T k)))
    (hs : ∀ k : ℕ, simple (M.restrict (box T k)))
    {n : ℕ} {τ : Fin n → ℝ} (hτ : Monotone τ)
    (ho : (M.restrict D).map Prod.fst = onTime τ) :
    ∃ z : Tuple n, Ordered 0 T (times z) ∧ M.restrict D = atoms z ∧ τ = times z := by
  have he (t : ℝ) : onTime τ {t} = M (slot t ∩ D) := by
    rw [← ho,Measure.map_apply measurable_fst (measurableSet_singleton _),
      ← show slot t = Prod.fst ⁻¹' {t} from rfl,Measure.restrict_apply (slot_meas _)]
  have hj := (onTime_inj τ).mp (fun t => (he t).trans_le (slot_le hd hs t))
  have ht (i : Fin n) : M (slot (τ i) ∩ D) = 1 := by
    rw [← he,onTime_count]
    rw [show Finset.univ.filter (fun j => τ j = τ i) = {i} by ext; simp [hj.eq_iff]]
    simp
  choose z htime hin hunit using fun i => lift_point hd hm hl (ht i)
  have heq : times z = τ := funext htime
  have hz : Function.Injective z := (show Function.Injective (times z) from heq ▸ hj).of_comp
  refine ⟨z,⟨?_,fun i => (hd (hin i)).1⟩,(match_iff hz M D).mpr ⟨hin,?_,hunit⟩,heq.symm⟩
  · rw [heq]
    exact fun _ _ hi => lt_of_le_of_ne (hτ hi.le) (hj.ne hi.ne)
  · have hh := onTime_mass τ
    rwa [← ho, Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ] at hh

/-- Only the one-dimensional observation is assumed. -/
theorem Raw.lift [IsProbabilityMeasure P] (h : Raw P N) (T : ℝ) :
    ∀ᵐ γ ∂P, ∀ D, D ⊆ strip T → MeasurableSet D →
      ∀ (r : Record), Monotone r.2 → ((N γ).restrict D).map Prod.fst = onTime r.2 →
        ∃ (m : ℕ) (z : Tuple m), Ordered 0 T (times z) ∧
          (N γ).restrict D = atoms z ∧ r = record z := by
  have hh : ∀ᵐ γ ∂P, ∀ k : ℕ, simple ((version N γ).restrict (box T k)) :=
    ae_all_iff.mpr (h.scattered.unit.simple T)
  filter_upwards [hh,h.version_ae] with γ hs he
  rw [← he]
  intro D hd hm r hτ ho
  obtain ⟨n,τ⟩ := r
  obtain ⟨z,hz,hz',hτ'⟩ := lift_times hd hm
    (fun k => version_list (box_meas _ _) (box_bound _ _) (box_pos _ _) _) hs hτ ho
  exact ⟨n,z,hz,hz',congrArg (fun f : Fin n → ℝ => (⟨n,f⟩ : Record)) hτ'⟩

end Points

end CountingBounds.Hidden
end

/-!
# The two real coordinates of the normalized signal
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

open ProbabilityTheory Set
open scoped NNReal
namespace Manuscript

/-- The two independent standard coordinates are divided by √2. -/
def state (t : ℝ) (x : (ℝ × ℝ) × Drivers.DriverPath × Drivers.DriverPath) : ℝ × ℝ :=
  (x.1.1 + x.2.1.w t.toNNReal / √2, x.1.2 + x.2.2.w t.toNNReal / √2)

theorem state_check : state = Drivers.signal := by
  funext t x
  ext <;> simp [state,Drivers.signal,Drivers.scaleCoord,div_eq_mul_inv,mul_comm]

end Manuscript

end CountingBounds.Hidden
end
