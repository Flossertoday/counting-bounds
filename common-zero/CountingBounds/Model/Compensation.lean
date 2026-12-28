module

public import CountingBounds.Model.Loop

@[expose] public section

/-!
# A finite-window insertion formula for past-dependent tests
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

def OnTuples (F : Measure Plane → ℝ≥0∞) :=
  ∀ n : ℕ, Measurable (fun z : Tuple n => F (atoms z))

def InsertStable (D : Set Plane) (F : Measure Plane → ℝ≥0∞) :=
  ∀ y ∈ D, ∀ (M : Measure Plane) [IsFiniteMeasure M], F (Measure.dirac y + M) = F M

def pointed (D : Set Plane) (F : Measure Plane → ℝ≥0∞) (x : Tuple 1) (M : Measure Plane) :=
  if x 0 ∈ D then F M else 0

theorem point_average (ν : Measure Plane) [IsFiniteMeasure ν] (D : Set Plane)
    (hd : MeasurableSet D) (c : ℝ≥0∞) :
    (∫⁻ x : Tuple 1, if x 0 ∈ D then c else 0 ∂iid ν 1) = c * ν D := by
  have he : (fun x : Tuple 1 => if x 0 ∈ D then c else 0) =
      (univ.pi (fun _ : Fin 1 => D)).indicator (fun _ => c) := by
    ext1 x
    simp [indicator_apply,Fin.forall_fin_one]
  rw [he,lintegral_indicator_const (MeasurableSet.univ_pi fun _ => hd),iid,Measure.pi_pi]
  simp

theorem point_meas {F : Measure Plane → ℝ≥0∞} (hf : OnTuples F)
    {D : Set Plane} (hd : MeasurableSet D) (m : ℕ) :
    Measurable (fun p : Tuple 1 × Tuple m => pointed D F p.1 (atoms p.2)) :=
  Measurable.ite (((measurable_pi_apply 0).comp measurable_fst) hd)
    ((hf m).comp measurable_snd) measurable_const

theorem point_off (D : Set Plane) (F : Measure Plane → ℝ≥0∞)
    (x : Tuple 1) (M : Measure Plane) (h : ¬Function.Injective x) :
    pointed D F x M = 0 := (h (fun _ _ _ => Subsingleton.elim _ _)).elim

theorem stable_average (ν : Measure Plane) [IsFiniteMeasure ν]
    {F : Measure Plane → ℝ≥0∞} (hf : OnTuples F)
    {D : Set Plane} (hd : MeasurableSet D) (he : InsertStable D F) :
    average ν (select (pointed D F)) = average ν F * ν D := by
  rw [extraction _ _ (point_meas hf hd) (point_off _ _),← point_average _ D hd]
  apply lintegral_congr
  intro x
  by_cases h : x 0 ∈ D
  · rw [ite_eq_left h]
    unfold Points.average
    refine tsum_congr fun m => congrArg (_ * ·) (lintegral_congr ?_)
    intro z
    have hh : atoms x = Measure.dirac (x 0) := by simp [atoms]
    simp only [pointed,ite_eq_left h,hh,he _ h]
  · simp [pointed,h,Points.average]

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} {N : Γ → Measure Plane}

theorem bounded_factor (hp : UnitPoisson P N) (T : ℝ) (k : ℕ)
    {F : Measure Plane → ℝ≥0∞} (hf : OnTuples F)
    {D : Set Plane} (hd : MeasurableSet D) (he : InsertStable D F) :
    (∫⁻ γ, F ((N γ).restrict (box T k)) * (N γ).restrict (box T k) D ∂P) =
      (∫⁻ γ, F ((N γ).restrict (box T k)) ∂P) * (area.restrict (box T k)) D := by
  have h₁ := hp.law _ (box_meas T k) (box_bound _ _) (box_pos _ _) F hf
  have h₂ := hp.law _ (box_meas T k) (box_bound _ _) (box_pos _ _)
    _ (selected_measurable _ (point_meas hf hd) (point_off _ _))
  rw [h₁.2, ←stable_average _ hf hd he, ←h₂.2]
  apply lintegral_congr_ae
  filter_upwards [hp.finite T] with γ hγ
  let _ := hγ k
  exact (point_average _ D hd _).symm

end CountingBounds.Compensation
end

/-!
# Restriction of any finite solution to a deterministic past
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

def before (u : ℝ) := {b : Plane | b.1 ≤ u}

theorem before_meas (u : ℝ) : MeasurableSet (before u) :=
  measurableSet_le measurable_fst measurable_const

def earlier (A : Gate) (u : ℝ) (r : Record) : Set Plane := A r ∩ before u

theorem earlier_causal {A : Gate} (h : Causal A) (u : ℝ) :
    Causal (earlier A u) := fun x y p hp => and_congr_left' (h x y p hp)

theorem earlier_borel {A : Gate} (h : GateBorel A) (u : ℝ) :
    GateBorel (earlier A u) :=
  fun n => (h n).and (measurableSet_setOfPred.mp (measurable_snd (before_meas u)))

def Through (r s : Record) (u : ℝ) : Prop :=
  ∀ v, v ≤ u → (v ∈ range r.2 ↔ v ∈ range s.2)

theorem earlier_atoms {n : ℕ} (z : Tuple n) (u : ℝ) :
    ∃ (m : ℕ) (w : Tuple m), (atoms z).restrict (before u) = atoms w ∧
      Through (record z) (record w) u ∧
      ∀ T, Ordered 0 T (times z) → Ordered 0 T (times w) := by
  let s := Finset.univ.filter fun i => z i ∈ before u
  let e := s.orderEmbOfFin rfl
  have he : ∀ i, z i ∈ before u ↔ ∃ j, e j = i := by
    intro i
    change _ ↔ i ∈ range (s.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    simp [s]
  refine ⟨s.card,z ∘ e,?_,?_,?_⟩
  · apply Measure.ext
    intro D hD
    rw [Measure.restrict_apply hD,atoms_apply,atoms_apply]
    have h₁ : ∑ i, (D ∩ before u).indicator (fun _ => (1:ℝ≥0∞)) (z i) =
        ∑ i ∈ s, D.indicator (fun _ => (1:ℝ≥0∞)) (z i) := by
      unfold s
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : z i ∈ before u <;> simp [indicator_apply,h]
    rw [h₁,← Finset.sum_finset_coe]
    exact ((s.orderIsoOfFin rfl).toEquiv.sum_comp (fun i : s =>
      D.indicator (fun _ => (1:ℝ≥0∞)) (z i))).symm
  · intro t ht
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,rfl⟩ := (he i).mp ht
      exact ⟨j,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
  · intro T h
    exact ⟨h.1.comp e.strictMono, fun j => h.2 (e j)⟩

theorem earlier_record {T : ℝ} {M : Measure Plane} {A : Gate} {n : ℕ} {z : Tuple n}
    (h : IsRecord T A M z) (ha : Causal A) (u : ℝ) :
    ∃ (m : ℕ) (w : Tuple m), IsRecord T (earlier A u) M w ∧ Through (record z) (record w) u := by
  obtain ⟨m,w,hw,ht,ho⟩ := earlier_atoms z u
  refine ⟨m,w,⟨ho T h.1,?_⟩,ht⟩
  have he : earlier A u (record w) = before u ∩ A (record z) := by
    ext p
    rw [earlier,mem_inter_iff,mem_inter_iff,and_comm]
    apply and_congr_right
    intro hp
    exact (ha _ _ p (fun v hv => ht v (hv.le.trans hp))).symm
  rw [he,← Measure.restrict_restrict (before_meas u),h.2,hw]

theorem same_history {S : Type*} [MeasurableSpace S] (s : S) {u : ℝ}
    {r r' : Record} (hr : Through r r' u)
    {C : Set (S × Record)} (hc : MeasurableSet[Canonical.history S u] C) :
    (s,r) ∈ C ↔ (s,r') ∈ C := by
  refine Canonical.agree ?_ hc
  rintro _ (⟨V,_,rfl⟩|⟨U,_,hu,rfl⟩)
  · exact Iff.rfl
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := (hr _ (hu hi)).mp ⟨i,rfl⟩
    exact ⟨j,hj ▸ hi⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := (hr _ (hu hj)).mpr ⟨j,rfl⟩
    exact ⟨i,hi ▸ hj⟩

end CountingBounds.Compensation
end

/-!
# Finite approximations to observations use no future points
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

variable {A : Gate} {T u : ℝ} {f : Record → ℝ≥0∞}

/-- A Borel functional on finite configurations; no measurable choice of a
solution is needed. The cap is harmless on configurations which have a solution. -/
def snapshot (T : ℝ) (A : Gate) (u : ℝ) (f : Record → ℝ≥0∞) (M : Measure Plane) :=
  min 1 (∑' n, select (score T (earlier A u) (fun z : Tuple n => f (record z))) M)

theorem snapshot_le (T : ℝ) (A : Gate) (u : ℝ) (f : Record → ℝ≥0∞) (M : Measure Plane) :
    snapshot T A u f M ≤ 1 := min_le_left _ _

theorem snapshot_meas (T u : ℝ) (hm : GateBorel A) (hf : Measurable f) :
    OnTuples (snapshot T A u f) := by
  intro m
  refine measurable_const.min (Measurable.tsum fun n => ?_)
  have h : Measurable (fun z : Tuple n => f (record z)) :=
    hf.comp ((stamp_meas n).comp (times_meas n))
  exact selected_measurable _ (score_meas T (earlier_borel hm u) h) (score_off _ _ _) m

theorem snapshot_eval {m : ℕ} {M : Measure Plane} [IsFiniteMeasure M] {z : Tuple m}
    (h : IsRecord T (earlier A u) M z) (hc : Causal A) (hf : ∀ r, f r ≤ 1) :
    snapshot T A u f M = f (record z) := by
  have he := earlier_causal hc u
  unfold snapshot
  rw [tsum_eq_single m,unique_score he h,min_eq_right (hf _)]
  intro n hn
  exact no_score (fun w hw => hn (congrArg Sigma.fst (same_record he hw h))) _

theorem earlier_equiv {M : Measure Plane} {y : Plane} (hy : u < y.1)
    {m : ℕ} (z : Tuple m) :
    IsRecord T (earlier A u) (Measure.dirac y + M) z ↔
      IsRecord T (earlier A u) M z := by
  have hh : y ∉ earlier A u (record z) := fun he => (not_le.mpr hy) he.2
  rw [IsRecord,IsRecord,Measure.restrict_add,restrict_dirac,ite_eq_right hh,zero_add]

theorem snapshot_stable (hc : Causal A) (hf : ∀ r, f r ≤ 1)
    {D : Set Plane} (hd : ∀ y ∈ D, u < y.1) :
    InsertStable D (snapshot T A u f) := by
  intro y hy M _
  have hh := hd y hy
  by_cases he : ∃ (m : ℕ) (z : Tuple m), IsRecord T (earlier A u) M z
  · obtain ⟨m,z,hz⟩ := he
    rw [snapshot_eval hz hc hf,snapshot_eval ((earlier_equiv hh _).mpr hz) hc hf]
  · unfold snapshot
    congr 1
    refine tsum_congr fun n => ?_
    have no : ∀ z : Tuple n, ¬ IsRecord T (earlier A u) M z := fun z h => he ⟨n,z,h⟩
    rw [no_score (N := Measure.dirac y + M) (fun z h => no z ((earlier_equiv hh z).mp h)),
        no_score no]

end CountingBounds.Compensation
end

/-!
# Expected future counts factor against all bounded past observations
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} {N : Γ → Measure Plane}
    {Y : Γ → Record} {A : Gate} {T u : ℝ} {f : Record → ℝ≥0∞} {D : Set Plane} {m : ℕ}

theorem count_eq (T : ℝ) (k : ℕ)
    (hd : MeasurableSet D) (he : D ⊆ box T k) :
    ∀ M : Measure Plane, M.restrict (box T k) D = M D := by
  intro M
  rw [Measure.restrict_apply hd, inter_eq_left.mpr he]

theorem expected [IsProbabilityMeasure P] (hp : UnitPoisson P N)
    (hd : MeasurableSet D) (he : D ⊆ box T m) :
    (∫⁻ γ, N γ D ∂P) = area D := by
  have h := bounded_factor hp T m (F := fun _ => 1) (fun _ => measurable_const) hd
    (fun _ _ _ _ => rfl)
  simpa only [count_eq T m hd he,one_mul,lintegral_const,measure_univ] using h

theorem past_approx (hp : UnitPoisson P N) (hc : Causal A) (hm : GateBorel A)
    (hs : ∀ r, A r ⊆ strip T) (hr : Realized P T A N Y)
    (hb : ∀ r, f r ≤ 1) (ha : ∀ r s, Through r s u → f r = f s) :
    ∀ᵐ γ ∂P, ∀ᶠ k in atTop, snapshot T A u f ((N γ).restrict (box T k)) = f (Y γ) := by
  filter_upwards [hr,hp.finite T] with γ hγ hfin
  obtain ⟨m,z,hz,hy⟩ := hγ
  obtain ⟨l,w,hw,ht⟩ := earlier_record hz hc u
  filter_upwards [hw.eventually (earlier_borel hm u) (fun r y hy => hs r hy.1)] with k hk
  let _ := hfin k
  rw [snapshot_eval hk hc hb,hy,ha _ _ ht]

theorem factor [IsProbabilityMeasure P] (hp : UnitPoisson P N) (hn : Measurable N)
    (hc : Causal A) (hm : GateBorel A) (hs : ∀ r, A r ⊆ strip T)
    (hr : Realized P T A N Y) (hf : Measurable f) (hb : ∀ r, f r ≤ 1)
    (ha : ∀ r s, Through r s u → f r = f s)
    (hd : MeasurableSet D) (hd' : ∀ y ∈ D, u < y.1) (he : D ⊆ box T m) :
    (∫⁻ γ, f (Y γ) * N γ D ∂P) = (∫⁻ γ, f (Y γ) ∂P) * area D := by
  let F := snapshot T A u f
  let X := fun (k : ℕ) (γ : Γ) => F ((N γ).restrict (box T k))
  have hmF := snapshot_meas T u hm hf
  have hmX (k : ℕ) : Measurable (X k) :=
    (hp.law _ (box_meas T k) (box_bound _ _) (box_pos _ _) F hmF).1
  have hX (k : ℕ) (γ : Γ) : X k γ ≤ 1 := snapshot_le _ _ _ _ _
  have ha' := past_approx hp hc hm hs hr hb ha
  have hlim : ∀ᵐ γ ∂P, Tendsto (fun k => X k γ) atTop (𝓝 (f (Y γ))) :=
    ha'.mono fun _ h => tendsto_const_nhds.congr' (EventuallyEq.symm h)
  have HD : area D ≠ ∞ := by
    rw [←count_eq T m hd he area]
    exact measure_ne_top _ _
  have hf₁ := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ => 1) hmX
    (fun k => ae_of_all _ (hX k)) (by simp) hlim
  have hf₂ := tendsto_lintegral_of_dominated_convergence (μ := P) (fun γ => N γ D)
    (fun k => (hmX k).mul ((Measure.measurable_coe hd).comp hn))
    (fun k => ae_of_all _ fun γ => mul_le_of_le_one_left' (hX k γ))
    (by rwa [expected hp hd he]) (ha'.mono fun γ h => tendsto_const_nhds.congr'
      (h.mono fun k hk => congrArg (· * N γ D) hk.symm))
  refine tendsto_nhds_unique_of_eventuallyEq hf₂ (ENNReal.Tendsto.mul_const hf₁ (.inr HD)) ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  have h := bounded_factor hp T k hmF hd (snapshot_stable hc hb hd')
  simpa only [Pi.mul_apply, Function.comp_apply,X,F,count_eq T k hd (he.trans (box_mono T hk))] using h

end CountingBounds.Compensation
end

/-!
# The predictable field on the sample record and a potential raw point
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

variable {S : Type*} [MeasurableSpace S]

def rectangles (S : Type*) [MeasurableSpace S] : Set (Set ((S × Record) × Plane)) :=
  {E | ∃ (u : ℝ) (C : Set (S × Record)) (D : Set Plane),
    MeasurableSet[Canonical.history S u] C ∧ MeasurableSet D ∧
    (∀ y ∈ D, u < y.1) ∧ E = C ×ˢ D}

@[instance_reducible] def field (S : Type*) [MeasurableSpace S] :=
  MeasurableSpace.generateFrom (rectangles S)

theorem increasing {u v : ℝ} (h : u ≤ v) :
    Canonical.history S u ≤ Canonical.history S v := by
  apply MeasurableSpace.generateFrom_le
  intro C hc
  apply MeasurableSpace.measurableSet_generateFrom
  rcases hc with hv|⟨U,hU,he,rfl⟩
  · exact Or.inl hv
  · exact Or.inr ⟨U,hU,he.trans (Iic_subset_Iic.mpr h),rfl⟩

theorem rect_pi (S : Type*) [MeasurableSpace S] : IsPiSystem (rectangles S) := by
  rintro _ ⟨u,C,D,hc,hd,hf,rfl⟩ _ ⟨v,C',D',hc',hd',hf',rfl⟩ _
  have ha : MeasurableSet[Canonical.history S (max u v)] C :=
    increasing (le_max_left u v) C hc
  have hb : MeasurableSet[Canonical.history S (max u v)] C' :=
    increasing (le_max_right u v) C' hc'
  refine ⟨max u v,C ∩ C',D ∩ D',ha.inter hb,hd.inter hd',
    fun y hy => max_lt (hf _ hy.1) (hf' _ hy.2),?_⟩
  ext p
  simp only [mem_inter_iff,mem_prod]
  tauto

theorem field_le : field S ≤ (inferInstance : MeasurableSpace ((S × Record) × Plane)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨u,C,D,hc,hd,_,rfl⟩
  exact (show MeasurableSet C from Canonical.history_le u C hc).prod hd

theorem time_meas : Measurable[field S, Canonical.predictable S]
    (fun z : (S × Record) × Plane => (z.1,z.2.1)) := by
  refine @measurable_generateFrom _ _ (field S) _ _ ?_
  rintro _ ⟨u,C,hc,rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨u,C,{p | u < p.1},hc,measurableSet_lt measurable_const measurable_fst,fun _ h => h,rfl⟩

theorem plane_meas : Measurable[field S] (fun z : (S × Record) × Plane => z.2) := by
  intro D hd
  let W := fun n : ℕ => (univ : Set (S × Record)) ×ˢ (D ∩ {p | -(n:ℝ) < p.1})
  have he : (fun z : (S × Record) × Plane => z.2) ⁻¹' D = ⋃ n, W n := by
    ext z
    simp only [W,mem_iUnion,mem_preimage,mem_prod,mem_univ,true_and,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_gt (-z.2.1)
      exact ⟨n,h,by linarith⟩
    · rintro ⟨n,h,_⟩; exact h
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSpace.measurableSet_generateFrom
    ⟨-(n:ℝ),univ,_,MeasurableSet.univ,hd.inter (measurableSet_lt measurable_const measurable_fst),
      fun _ h => h.2,rfl⟩

end CountingBounds.Compensation
end

/-!
# Measurably attach the observed data to every raw point in a bounded window
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

variable {X Γ : Type*} [MeasurableSpace X] [MeasurableSpace Γ]
    {K : Γ → Measure Plane} {Y : Γ → X} {P : Measure Γ}

def attach (Y : Γ → X) (K : Γ → Measure Plane) (γ : Γ) : Measure (X × Plane) :=
  (K γ).map (Prod.mk (Y γ))

theorem attach_meas (hy : Measurable Y) (hk : Measurable K)
    (hf : ∀ γ, IsFiniteMeasure (K γ)) : Measurable (attach Y K) := by
  refine Measure.measurable_of_measurable_coe _ fun D hd => ?_
  simp only [attach, Measure.map_apply measurable_prodMk_left hd]
  induction D, hd using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic D he =>
    obtain ⟨U,hu,V,hv,rfl⟩ := he
    simp only [mk_preimage_prod_right_eq_if]
    have hh : Measurable (fun γ => if Y γ ∈ U then K γ V else 0) :=
      Measurable.ite (hy hu) ((Measure.measurable_coe hv).comp hk) measurable_const
    convert hh using 1
    funext γ
    by_cases h : Y γ ∈ U <;> simp [h]
  | compl D hd ih =>
    have he (γ : Γ) : K γ (Prod.mk (Y γ) ⁻¹' Dᶜ) =
        K γ univ - K γ (Prod.mk (Y γ) ⁻¹' D) := by
      let _ := hf γ
      rw [preimage_compl,measure_compl (measurable_prodMk_left hd) (measure_ne_top _ _)]
    simp_rw [he]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hk).sub ih
  | iUnion f hdis hmeas ih =>
    have he (γ : Γ) : K γ (Prod.mk (Y γ) ⁻¹' ⋃ n, f n) =
        ∑' n, K γ (Prod.mk (Y γ) ⁻¹' f n) := by
      rw [preimage_iUnion,measure_iUnion (hdis.mono fun _ _ => .preimage _)
        (fun i => measurable_prodMk_left (hmeas i))]
    simp_rw [he]
    exact Measurable.tsum ih

theorem attach_ae (hy : Measurable Y) (hk : Measurable K)
    (hf : ∀ᵐ γ ∂P, IsFiniteMeasure (K γ)) : AEMeasurable (attach Y K) P := by
  let K' := fun γ => if K γ univ = ∞ then (0 : Measure Plane) else K γ
  have hk' : Measurable K' := Measurable.ite
    (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hk) measurable_const)
    measurable_const hk
  have hf' (γ : Γ) : IsFiniteMeasure (K' γ) := by
    unfold K'
    split
    · infer_instance
    · exact ⟨lt_top_iff_ne_top.mpr (by assumption)⟩
  refine (attach_meas hy hk' hf').aemeasurable.congr ?_
  filter_upwards [hf] with γ hγ
  simp only [attach,K',ite_eq_right (measure_ne_top (K γ) univ)]

theorem attach_bind (hy : Measurable Y) (hk : Measurable K)
    (hf : ∀ᵐ γ ∂P, IsFiniteMeasure (K γ)) {F : X × Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂P.bind (attach Y K)) = ∫⁻ γ, ∫⁻ b, F (Y γ,b) ∂K γ ∂P := by
  rw [Measure.lintegral_bind (attach_ae hy hk hf) hF.aemeasurable]
  exact lintegral_congr fun _ => lintegral_map hF measurable_prodMk_left

theorem restrict_meas (hk : Measurable K) {W : Set Plane} (hw : MeasurableSet W) :
    Measurable (fun γ => (K γ).restrict W) := by
  refine Measure.measurable_of_measurable_coe _ fun S hs => ?_
  simp only [Measure.restrict_apply hs]
  exact (Measure.measurable_coe (hs.inter hw)).comp hk

end CountingBounds.Compensation
end

/-!
# The raw counting measure and area agree on the predictable field
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

variable {X Γ S : Type*} [MeasurableSpace X] [MeasurableSpace Γ] [MeasurableSpace S]
    {K : Γ → Measure Plane} {P : Measure Γ}

def test (C : Set X) (x : X) : ℝ≥0∞ := if x ∈ C then 1 else 0

theorem test_meas {C : Set X} (h : MeasurableSet C) : Measurable (test C) :=
  Measurable.ite h measurable_const measurable_const

omit [MeasurableSpace X] in
theorem test_le (C : Set X) (x : X) : test C x ≤ 1 := by
  unfold test; split <;> simp

theorem rect_mass {B : Γ → X} (hy : Measurable B) (hk : Measurable K)
    (hf : ∀ᵐ γ ∂P, IsFiniteMeasure (K γ))
    {C : Set X} {D : Set Plane} (hc : MeasurableSet C) (hd : MeasurableSet D) :
    P.bind (attach B K) (C ×ˢ D) = ∫⁻ γ, test C (B γ) * K γ D ∂P := by
  rw [Measure.bind_apply (hc.prod hd) (attach_ae hy hk hf)]
  apply lintegral_congr
  intro γ
  rw [attach,Measure.map_apply measurable_prodMk_left (hc.prod hd),
    mk_preimage_prod_right_eq_if]
  by_cases h : B γ ∈ C <;> simp [test,h]

theorem total_mass {B : Γ → X} (hy : Measurable B) (hk : Measurable K)
    (hf : ∀ᵐ γ ∂P, IsFiniteMeasure (K γ)) :
    P.bind (attach B K) univ = ∫⁻ γ, K γ univ ∂P := by
  rw [Measure.bind_apply MeasurableSet.univ (attach_ae hy hk hf)]
  simp only [attach,Measure.map_apply measurable_prodMk_left MeasurableSet.univ,preimage_univ]

variable [IsProbabilityMeasure P] {T : ℝ} {N : Γ → Measure Plane} {Y : Γ → Record} {A : Gate}

theorem in_window (hp : UnitPoisson P N) (hn : Measurable N) (hy : Measurable Y)
    (hc : Causal A) (hm : GateBorel A) (hs : ∀ r, A r ⊆ strip T)
    (hr : Realized P T A N Y) (s : S) (k : ℕ) :
    let B := fun γ => (s,Y γ)
    let M := P.bind (attach B fun γ => (N γ).restrict (box T k))
    let Q := P.bind (attach B fun _ => area.restrict (box T k))
    M.trim field_le = Q.trim field_le := by
  intro B M Q
  have hB : Measurable B := measurable_const.prodMk hy
  have hN := restrict_meas hn (box_meas T k)
  have hf := (hp.finite T).mono (fun _ h => h k)
  have ha : Measurable (fun _ : Γ => area.restrict (box T k)) := measurable_const
  have hg : ∀ᵐ _ : Γ ∂P, IsFiniteMeasure (area.restrict (box T k)) := ae_of_all _ fun _ => inferInstance
  have hM : M univ = (area.restrict (box T k)) univ := by
    unfold M
    rw [total_mass hB hN hf]
    simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact expected hp (box_meas T k) (Subset.refl _)
  have hQ : Q univ = (area.restrict (box T k)) univ := by
    unfold Q
    rw [total_mass hB ha hg,lintegral_const,show P univ = 1 from measure_univ,mul_one]
  have hfin : IsFiniteMeasure M := ⟨by rw [hM]; exact measure_lt_top _ _⟩
  refine @Measure.ext _ (field S) _ _ fun C hC => ?_
  rw [trim_measurableSet_eq field_le hC,trim_measurableSet_eq field_le hC]
  refine ext_on_measurableSpace_of_generate_finite _ (rectangles S) ?_ field_le rfl
    (rect_pi S) (hM.trans hQ.symm) hC
  rintro _ ⟨u,U,D,hu,hd,hfuture,rfl⟩
  have hU : MeasurableSet U := Canonical.history_le u U hu
  unfold M Q
  rw [rect_mass hB hN hf hU hd,rect_mass hB ha hg hU hd]
  have htest : Measurable (fun r => test U (s,r)) := (test_meas hU).comp measurable_prodMk_left
  have he (r t : Record) (h : Through r t u) : test U (s,r) = test U (s,t) := by
    simp only [test,same_history s h hu]
  simp only [Measure.restrict_apply hd,B]
  rw [factor hp hn hc hm hs hr htest (fun _ => test_le _ _) he
       (hd.inter (box_meas T k)) (fun y h => hfuture y h.1) inter_subset_right]
  exact (lintegral_mul_const _ ((test_meas hU).comp hB)).symm

end CountingBounds.Compensation
end

/-!
# Compensation for all nonnegative predictable tests up the entire height strip
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

variable {Γ X S : Type*} [MeasurableSpace Γ] [MeasurableSpace X] [MeasurableSpace S]
    {P : Measure Γ} {T : ℝ} {N : Γ → Measure Plane} {Y : Γ → Record} {A : Gate}

theorem boxes (T : ℝ) : (⋃ k, box T k) = strip T := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨_,h⟩ => ⟨h.1,h.2.1⟩,fun h => (eventually_box h).exists⟩

theorem exhaust {B : Γ → X} (hy : Measurable B) (hn : Measurable N)
    (hfin : ∀ᵐ γ ∂P, ∀ k, IsFiniteMeasure ((N γ).restrict (box T k)))
    {F : X × Plane → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ γ, ∫⁻ b in strip T, F (B γ,b) ∂N γ ∂P) =
      ⨆ k : ℕ, ∫⁻ γ, ∫⁻ b in box T k, F (B γ,b) ∂N γ ∂P := by
  let Z := fun (k : ℕ) γ => ∫⁻ b in box T k, F (B γ,b) ∂N γ
  have hm (k : ℕ) : AEMeasurable (Z k) P := by
    have hh := attach_ae hy (restrict_meas hn (box_meas T k)) (hfin.mono (fun _ h => h k))
    exact ((Measure.measurable_lintegral hF).comp_aemeasurable hh).congr
      (ae_of_all _ fun _ => lintegral_map hF measurable_prodMk_left)
  have mono : Monotone Z := fun _ _ h _ => lintegral_mono_set (box_mono T h)
  rw [←lintegral_iSup' hm (ae_of_all _ fun γ _ _ h => mono h γ)]
  exact lintegral_congr fun γ => by
    rw [← boxes T,setLIntegral_iUnion_of_directed _ (box_mono T).directed_le]

theorem compensation [IsProbabilityMeasure P] (hp : UnitPoisson P N)
    (hn : Measurable N) (hy : Measurable Y)
    (hc : Causal A) (hm : GateBorel A) (hs : ∀ r, A r ⊆ strip T)
    (hr : Realized P T A N Y) (s : S)
    {F : (S × Record) × Plane → ℝ≥0∞} (hF : Measurable[field S] F) :
    (∫⁻ γ, ∫⁻ b in strip T, F ((s,Y γ),b) ∂N γ ∂P) =
      ∫⁻ γ, ∫⁻ b in strip T, F ((s,Y γ),b) ∂area ∂P := by
  have ht : Measurable F := hF.mono field_le le_rfl
  have hB : Measurable (fun γ => (s,Y γ)) := measurable_const.prodMk hy
  have ha : Measurable (fun _ : Γ => area) := measurable_const
  have hf : ∀ᵐ _ : Γ ∂P, ∀ k, IsFiniteMeasure (area.restrict (box T k)) :=
    ae_of_all _ fun _ _ => inferInstance
  rw [exhaust hB hn (hp.finite T) ht,exhaust hB ha hf ht]
  apply iSup_congr
  intro k
  rw [←attach_bind hB (restrict_meas hn (box_meas T k))
    ((hp.finite T).mono (fun _ h => h k)) ht,←attach_bind hB
      (restrict_meas ha (box_meas T k)) (hf.mono (fun _ h => h k)) ht]
  exact (lintegral_trim field_le hF).symm.trans
    ((congrArg (fun M => ∫⁻ x, F x ∂M) (in_window hp hn hy hc hm hs hr s k)).trans
      (lintegral_trim field_le hF))

end CountingBounds.Compensation
end

/-!
# From the raw Poisson measure to actual click sums
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {P : Measure Γ} {T : ℝ} {N : Γ → Measure Plane} {Y : Γ → Record}
    {L : (S × Record) × ℝ → ℝ} {f : (S × Record) × ℝ → ℝ≥0∞}

def gated (T : ℝ) (L : (S × Record) × ℝ → ℝ) (f : (S × Record) × ℝ → ℝ≥0∞)
    (z : (S × Record) × Plane) :=
  if z.2.1 ∈ Ioc 0 T ∧ z.2.2 ∈ Ioc 0 (L (z.1,z.2.1)) then f (z.1,z.2.1) else 0

theorem gated_meas (T : ℝ) (hL : Measurable[Canonical.predictable S] L)
    (hf : Measurable[Canonical.predictable S] f) :
    Measurable[field S] (gated T L f) := by
  let : MeasurableSpace ((S × Record) × Plane) := field S
  have h := @plane_meas S _
  exact Measurable.ite ((measurableSet_Ioc.preimage h.fst).inter
      ((measurableSet_lt measurable_const h.snd).inter
       (measurableSet_le h.snd (hL.comp time_meas))))
    (hf.comp time_meas) measurable_const

abbrev rateAt (L : (S × Record) × ℝ → ℝ) (s : S) : Rate :=
  fun r u => L ((s,r),u)

theorem rate_meas (hL : Measurable[Canonical.predictable S] L) (s : S) :
    Measurable (Function.uncurry (rateAt L s)) :=
  (hL.mono Canonical.predictable_le le_rfl).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem gated_restrict (T : ℝ) (hL : Measurable[Canonical.predictable S] L)
    (f : (S × Record) × ℝ → ℝ≥0∞) (s : S) (r : Record) (ν : Measure Plane) :
    (∫⁻ b in strip T, gated T L f ((s,r),b) ∂ν) =
      ∫⁻ b in gate T (rateAt L s) r, f ((s,r),b.1) ∂ν := by
  have he : (fun b => gated T L f ((s,r),b)) = (gate T (rateAt L s) r).indicator
      (fun p => f ((s,r),p.1)) := by
    funext b
    by_cases h : b ∈ gate T (rateAt L s) r
    · rw [indicator_of_mem h]
      exact ite_eq_left h
    · rw [indicator_of_notMem h]
      exact ite_eq_right h
  rw [he,lintegral_indicator ((gate_borel T (rate_meas hL s)).section_meas _),
    Measure.restrict_restrict_of_subset (gate_strip T (rateAt L s) r)]

theorem height (T : ℝ) (hL : Measurable[Canonical.predictable S] L)
    (hf : Measurable[Canonical.predictable S] f) (s : S) (r : Record) :
    (∫⁻ b in strip T, gated T L f ((s,r),b) ∂area) =
      ∫⁻ u in Ioc 0 T, f ((s,r),u) * ENNReal.ofReal (L ((s,r),u)) := by
  have hm : Measurable (fun b : Plane => gated T L f ((s,r),b)) := ((gated_meas T hL hf).mono field_le le_rfl).comp
    (measurable_prodMk_left (x := (s,r)))
  have he : (∫⁻ b in strip T, gated T L f ((s,r),b) ∂area) =
      ∫⁻ b, gated T L f ((s,r),b) ∂area := by
    rw [←lintegral_indicator (show MeasurableSet (strip T) from measurableSet_Ioc.prod measurableSet_Ioi)]
    refine lintegral_congr fun b => ?_
    by_cases hb : b ∈ strip T
    · exact indicator_of_mem hb _
    rw [indicator_of_notMem hb,gated,ite_eq_right (fun h => hb ⟨h.1,h.2.1⟩)]
  rw [he,area]
  rw [lintegral_prod _ hm.aemeasurable,←lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Ioc 0 T
  · rw [indicator_of_mem hu]
    simp only [gated,hu,true_and]
    rw [←show (Ioc 0 (L ((s,r),u))).indicator (fun _ => f ((s,r),u)) =
       (fun y => if y ∈ Ioc 0 (L ((s,r),u)) then f ((s,r),u) else 0)
       by funext y; simp [indicator],lintegral_indicator measurableSet_Ioc,
       setLIntegral_const,Real.volume_Ioc,sub_zero]
  · simp [gated,hu]

def clicks (f : (S × Record) × ℝ → ℝ≥0∞) (d : S × Record) :=
  ∑ i, f (d,d.2.2 i)

theorem accepted [IsProbabilityMeasure P] (hp : UnitPoisson P N)
    (hn : Measurable N) (hy : Measurable Y) (s : S)
    (hL : Measurable[Canonical.predictable S] L)
    (hc : Causal (gate T (rateAt L s)))
    (hr : Realized P T (gate T (rateAt L s)) N Y)
    (hf : Measurable[Canonical.predictable S] f) :
    (∫⁻ γ, clicks f (s,Y γ) ∂P) =
      ∫⁻ γ, ∫⁻ u in Ioc 0 T, f ((s,Y γ),u) * ENNReal.ofReal (L ((s,Y γ),u)) ∂volume ∂P := by
  refine Eq.trans ?_ ((compensation hp hn hy hc (gate_borel T (rate_meas hL s))
    (gate_strip T (rateAt L s)) hr s (gated_meas T hL hf)).trans
      (lintegral_congr fun γ => height T hL hf s (Y γ)))
  apply lintegral_congr_ae
  filter_upwards [hr] with γ h
  obtain ⟨m,z,hz,e⟩ := h
  rw [gated_restrict T hL f,e,hz.2,atoms,lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac]
  rfl

end CountingBounds.Compensation
end

/-!
# From observed timestamps to raw Poisson compensation
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

variable {S Γ Ω : Type*} [MeasurableSpace S] [MeasurableSpace Γ] [MeasurableSpace Ω]
    {P : Measure Γ} [IsProbabilityMeasure P] {T : ℝ} {N : Γ → Measure Plane}
    {L : (S × Record) × ℝ → ℝ} {f : (S × Record) × ℝ → ℝ≥0∞}

theorem clock_meas : Measurable[Canonical.predictable S]
    (fun z : (S × Record) × ℝ => z.2) := by
  let : MeasurableSpace ((S × Record) × ℝ) := Canonical.predictable S
  apply measurable_of_Ioi
  intro u
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨u,univ,MeasurableSet.univ,by ext; simp⟩

theorem clicks_meas (hf : Measurable[Canonical.predictable S] f) :
    Measurable (clicks f) := by
  apply by_length_right
  intro n
  change Measurable (fun a : S × (Fin n → ℝ) => ∑ i, f ((a.1,stamp n a.2),a.2 i))
  apply Finset.measurable_fun_sum
  intro i _
  exact (hf.mono Canonical.predictable_le le_rfl).comp
      ((measurable_fst.prodMk ((stamp_meas n).comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp measurable_snd))

theorem cause (T : ℝ) (hL : Measurable[Canonical.predictable S] L) (s : S) :
    Causal (gate T (rateAt L s)) := by
  let a := fun d t => (L (d,t),(0 : ℝ))
  let : MeasurableSpace ((S × Record) × ℝ) := Canonical.predictable S
  have hm : Measurable[Canonical.predictable S] (Function.uncurry a) := hL.prodMk measurable_const
  intro r r' x h
  have he : L ((s,r),x.1) = L ((s,r'),x.1) :=
    congrArg Prod.fst (Canonical.strict_past hm s r r' x.1 h)
  simp only [gate,mem_ofPred_eq,rateAt,he]

theorem raw_slice (hn : Raw P N) {Y : Γ → Record} (hy : Measurable Y) (s : S)
    (hL : Measurable[Canonical.predictable S] L)
    (hthin : ∀ᵐ γ ∂P, Monotone (Y γ).2 ∧
      ((N γ).restrict (gate T (rateAt L s) (Y γ))).map Prod.fst = onTime (Y γ).2)
    (hf : Measurable[Canonical.predictable S] f) :
    (∫⁻ γ, clicks f (s,Y γ) ∂P) =
      ∫⁻ γ, ∫⁻ u in Ioc 0 T, f ((s,Y γ),u) * ENNReal.ofReal (L ((s,Y γ),u)) ∂volume ∂P := by
  refine accepted hn.scattered.unit hn.version_meas hy s hL (cause T hL s) ?_ hf
  filter_upwards [hthin,hn.lift T,hn.version_ae] with γ h hl he
  obtain ⟨m,z,hz,heq,hy⟩ := hl _ (gate_strip T (rateAt L s) (Y γ))
    ((gate_borel T (rate_meas hL s)).section_meas _) (Y γ) h.1 h.2
  rw [hy] at heq
  exact ⟨m,z,⟨hz,he ▸ heq⟩,hy⟩

end CountingBounds.Compensation
end

/-!
# An independent signal, a seed and the underlying random measure
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

variable {S Γ Ω : Type*} [MeasurableSpace S] [MeasurableSpace Γ] [MeasurableSpace Ω]
    {μ : Measure Ω} {ρ : Measure S} {P : Measure Γ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure ρ]
    {T : ℝ} {N : Γ → Measure Plane}
    {f : (S × Record) × ℝ → ℝ≥0∞}

theorem raw_feedback (hn : Raw P N)
    {Y : Ω × S × Γ → Record} (hy : Measurable Y)
    {L : Ω → (S × Record) × ℝ → ℝ} (hm : Measurable (Function.uncurry L))
    (hl : ∀ ω, Measurable[Canonical.predictable S] (L ω))
    (hthin : ∀ᵐ x ∂trials μ ρ P, Monotone (Y x).2 ∧
      ((N x.2.2).restrict (gate T (rateAt (L x.1) x.2.1) (Y x))).map Prod.fst = onTime (Y x).2)
    (hf : Measurable[Canonical.predictable S] f) :
    (∫⁻ x, clicks f (x.2.1,Y x) ∂trials μ ρ P) =
      ∫⁻ x, ∫⁻ u in Ioc 0 T, f ((x.2.1,Y x),u) *
        ENNReal.ofReal (L x.1 ((x.2.1,Y x),u)) ∂volume ∂trials μ ρ P := by
  have hd : Measurable (fun x : Ω × S × Γ => (x.2.1,Y x)) :=
    measurable_snd.fst.prodMk hy
  have h₁ : Measurable (fun x : Ω × S × Γ => clicks f (x.2.1,Y x)) :=
    (clicks_meas hf).comp hd
  have hp : Measurable (fun p : (Ω × S × Γ) × ℝ => ((p.1.2.1,Y p.1),p.2)) :=
    (hd.comp measurable_fst).prodMk measurable_snd
  have h₂ : Measurable (fun x : Ω × S × Γ => ∫⁻ u in Ioc 0 T,
      f ((x.2.1,Y x),u) * ENNReal.ofReal (L x.1 ((x.2.1,Y x),u))) :=
    (((hf.mono Canonical.predictable_le le_rfl).comp hp).mul
      (hm.comp (measurable_fst.fst.prodMk hp)).ennreal_ofReal).lintegral_prod_right'
  refine (lintegral_prod _ h₁.aemeasurable).trans (Eq.trans ?_
    (lintegral_prod _ h₂.aemeasurable).symm)
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hthin] with ω hω
  refine (lintegral_prod _ (h₁.comp measurable_prodMk_left).aemeasurable).trans (Eq.trans ?_
    (lintegral_prod _ (h₂.comp measurable_prodMk_left).aemeasurable).symm)
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hω] with s hs
  exact raw_slice hn (Y := fun γ => Y (ω,s,γ))
    (hy.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) s (hl ω) hs hf

end CountingBounds.Compensation
end

/-!
# Compensation from the observed time projection alone
-/

noncomputable section
namespace CountingBounds.Compensation
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Set
open scoped Classical

open Drivers

variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {P : Measure Γ} {ρ : Measure S} [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
    {T : ℝ} {N : Γ → Measure Plane}
    {f : (S × Record) × ℝ → ℝ≥0∞}

theorem signal_meas : Measurable (Function.uncurry signal) :=
  measurable_uncurry_of_continuous_of_measurable Drivers.paths
    fun t => (Drivers.read t).mono (memo_meas t).comap_le le_rfl

def loss (A : S × Record → ℝ → Plane) (ω : Space) (z : (S × Record) × ℝ) :=
  q (signal z.2 ω - A z.1 z.2)

theorem loss_meas {A : S × Record → ℝ → Plane}
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    Measurable (Function.uncurry (loss A)) :=
  measurable_q.comp ((signal_meas.comp (measurable_snd.snd.prodMk measurable_fst)).sub
    ((ha.mono Canonical.predictable_le le_rfl).comp measurable_snd))

theorem loss_predictable {A : S × Record → ℝ → Plane}
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) (ω : Space) :
    Measurable[Canonical.predictable S] (loss A ω) := by
  let : MeasurableSpace ((S × Record) × ℝ) := Canonical.predictable S
  exact measurable_q.comp (((Drivers.paths ω).measurable.comp clock_meas).sub ha)

/-- No Brownian property or moment bound is needed for this identity.
The whole signal can have any law independent of the seed and point driver. -/
theorem from_original {μ : Measure Space} (hn : Raw P N)
    {A : S × Record → ℝ → Plane}
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    {Y : Space × S × Γ → Record} (hy : Measurable Y)
    (hthin : ∀ᵐ x ∂μ.prod (ρ.prod P), Monotone (Y x).2 ∧
      ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 T ∧
        b.2 ∈ Ioc 0 (q (signal b.1 x.1 - A (x.2.1,Y x) b.1))}).map Prod.fst =
          ∑ i, Measure.dirac ((Y x).2 i))
    (hf : Measurable[Canonical.predictable S] f) :
    (∫⁻ x, ∑ i, f ((x.2.1,Y x),(Y x).2 i) ∂μ.prod (ρ.prod P)) =
      ∫⁻ x, ∫⁻ t in Ioc 0 T, f ((x.2.1,Y x),t) *
        ENNReal.ofReal (q (signal t x.1 - A (x.2.1,Y x) t)) ∂volume ∂μ.prod (ρ.prod P) :=
  raw_feedback hn hy (loss_meas ha) (loss_predictable ha) hthin hf

theorem count {μ : Measure Space} (hn : Raw P N)
    {A : S × Record → ℝ → Plane}
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    {Y : Space × S × Γ → Record} (hy : Measurable Y)
    (hthin : ∀ᵐ x ∂μ.prod (ρ.prod P), Monotone (Y x).2 ∧
      ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 T ∧
        b.2 ∈ Ioc 0 (q (signal b.1 x.1 - A (x.2.1,Y x) b.1))}).map Prod.fst =
          ∑ i, Measure.dirac ((Y x).2 i)) :
    (∫⁻ x, (↑(Y x).1 : ℝ≥0∞) ∂μ.prod (ρ.prod P)) =
      ∫⁻ x, ∫⁻ t in Ioc 0 T,
        ENNReal.ofReal (q (signal t x.1 - A (x.2.1,Y x) t)) ∂volume ∂μ.prod (ρ.prod P) := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one,one_mul] using
    from_original hn ha hy hthin (f := fun _ => 1) measurable_const

end CountingBounds.Compensation
end
