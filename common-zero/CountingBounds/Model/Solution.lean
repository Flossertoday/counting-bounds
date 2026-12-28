module

public import CountingBounds.Model.Compensation

@[expose] public section

/-!
# Measurably reading a stabilised sequence of finite records
-/

noncomputable section
namespace CountingBounds.Solve
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Compensation Set ProbabilityTheory
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

def coords (m : ℕ) (r : Record) : Fin m → ℝ :=
  if h : r.1 = m then h ▸ r.2 else 0

theorem coords_meas (m : ℕ) : Measurable (coords m) := by
  apply by_length
  intro n
  by_cases h : n = m
  · subst n
    simp [coords]
    exact measurable_id
  · simp only [coords,stamp,dite_eq_right h]
    exact measurable_const

def pack (n : ℕ) (f : ∀ m, Fin m → ℝ) : Record := ⟨n,f n⟩

theorem pack_meas {n : X → ℕ} {f : ∀ m, X → Fin m → ℝ}
    (hn : Measurable n) (hf : ∀ m, Measurable (f m)) :
    Measurable (fun x => pack (n x) (fun m => f m x)) := by
  have hs : Measurable (fun p : X × ℕ => pack p.2 (fun m => f m p.1)) :=
    measurable_from_prod_countable_left fun m => (stamp_meas m).comp (hf m)
  exact hs.comp (measurable_id.prodMk hn)

def eventualRecord (R : ℕ → Record) : Record :=
  pack (liminf (fun k => (R k).1) atTop)
    (fun m i => liminf (fun k => coords m (R k) i) atTop)

theorem eventual_meas {R : ℕ → X → Record} (h : ∀ k, Measurable (R k)) :
    Measurable (fun x => eventualRecord (fun k => R k x)) := by
  refine pack_meas (n := fun x => liminf (fun k => (R k x).1) atTop)
    (f := fun m x i => liminf (fun k => coords m (R k x) i) atTop) ?_ ?_
  · exact Measurable.liminf fun k => length_meas.comp (h k)
  · exact fun m => Measurable.of_eval fun i =>
      Measurable.liminf fun k => (measurable_pi_apply i).comp ((coords_meas m).comp (h k))

theorem eventual_read {R : ℕ → Record} {r : Record}
    (h : ∀ᶠ k in atTop, R k = r) : eventualRecord R = r := by
  have he : liminf (fun k => (R k).1) atTop = r.1 :=
    (tendsto_const_nhds.congr' (h.mono fun _ hk => congrArg Sigma.fst hk.symm)).liminf_eq
  have hh (m : ℕ) (i : Fin m) : liminf (fun k => coords m (R k) i) atTop = coords m r i :=
    (tendsto_const_nhds.congr'
      (h.mono fun _ hk => congrArg (fun v => coords m v i) hk.symm)).liminf_eq
  rw [eventualRecord,he]
  simp_rw [hh]
  simp [pack,coords]

end CountingBounds.Solve
end

/-!
# Recovering the sorted projection measurably without any simplicity premise
-/

noncomputable section
namespace CountingBounds.Solve
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Compensation Set ProbabilityTheory
open scoped Classical

theorem time_rank {n : ℕ} {z : Tuple n} (h : Monotone (times z))
    (i : Fin n) (r : ℝ) :
    (z i).1 ≤ r ↔ (i.val:ℝ≥0∞) < atoms z (Prod.fst ⁻¹' Iic r) := by
  rw [atoms_apply]
  simp_rw [indicator_apply]
  rw [Finset.sum_boole,Nat.cast_lt]
  constructor
  · intro he
    have hi : Finset.Iic i ⊆ Finset.univ.filter (fun j => z j ∈ Prod.fst ⁻¹' Iic r) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h (Finset.mem_Iic.mp hj)).trans he⟩
    have hk := Finset.card_le_card hi
    rw [Fin.card_Iic] at hk
    exact hk
  · intro hi
    by_contra! he
    have hj : Finset.univ.filter (fun j => z j ∈ Prod.fst ⁻¹' Iic r) ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hj'
      exact he.not_ge ((h hj').trans (Finset.mem_filter.mp hj).2)
    have hk := Finset.card_le_card hj
    rw [Fin.card_Iio] at hk
    exact hi.not_ge hk

theorem atoms_time {m : ℕ} (z : Tuple m) :
    (atoms z).map Prod.fst = onTime (times z) := by
  unfold atoms onTime
  rw [Measure.map_finset_sum measurable_fst.aemeasurable]
  simp_rw [Measure.map_dirac]
  rfl

theorem chronological {μ : Measure Plane} (h : Listed μ) :
    ∃ (n : ℕ) (z : Tuple n), μ = atoms z ∧ Monotone (times z) := by
  obtain ⟨n,z,hz⟩ := h
  refine ⟨n,z ∘ _root_.Tuple.sort (times z),?_,_root_.Tuple.monotone_sort (times z)⟩
  rw [atoms_perm,hz]

theorem read_sorted {X : Type*} [MeasurableSpace X] {M : X → Measure Plane}
    (hm : ∀ B, MeasurableSet B → Measurable (fun x => M x B)) (hl : ∀ x, Listed (M x)) :
    ∃ F : X → Record, Measurable F ∧
      ∀ x, Monotone (F x).2 ∧ (M x).map Prod.fst = onTime (F x).2 := by
  choose n z hz hs using fun x => chronological (hl x)
  have he (x : X) : M x univ = n x := by rw [hz,atoms_mass]
  have hn : Measurable n := by
    apply measurable_to_countable
    intro x
    convert (hm _ MeasurableSet.univ) (measurableSet_singleton (n x : ℝ≥0∞)) using 1
    ext y
    simp [he]
  let F := fun x => record (z x)
  refine ⟨F,?_,fun x => ⟨hs x,(hz x ▸ atoms_time (z x))⟩⟩
  let f (m : ℕ) (x : X) : Fin m → ℝ := coords m (F x)
  have hF : F = (fun x => pack (n x) (fun m => f m x)) := by
    funext x
    simp [pack,f,coords,F,record]
  rw [hF]
  apply pack_meas hn (f := f)
  intro m
  apply Measurable.of_eval
  intro i
  apply measurable_of_Iic
  intro r
  have hm' := (hn.eq_const m).setOf.ite
    (measurableSet_lt (measurable_const (a := (i.val:ℝ≥0∞)))
      (hm (Prod.fst ⁻¹' Iic r) (measurable_fst measurableSet_Iic)))
    ((measurable_const (a := (0:ℝ)) (β := X)) (measurableSet_Iic (a := r)))
  apply hm'.congr
  ext x
  by_cases hx : n x = m
  · subst m
    simp [Set.ite,f,coords,F,record]
    rw [hz]
    exact (time_rank (hs x) i r).symm
  · simp [Set.ite,f,coords,F,record,hx]

end CountingBounds.Solve
end

/-!
# Time of an earlier raw point gives a strictly smaller rank
-/

noncomputable section
namespace CountingBounds.Solve
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Compensation Set ProbabilityTheory
open scoped Classical

open Finset

variable {n : ℕ} {z : Tuple n} {D : Gate} {F : Record → Record}

def Step (M : Measure Plane) (D : Gate) (F : Record → Record) : Prop :=
  ∀ r, Monotone (F r).2 ∧ (M.restrict (D r)).map Prod.fst = onTime (F r).2

def prior (z : Tuple n) (t : ℝ) := Finset.univ.filter fun i => (z i).1 < t

theorem prior_lt (z : Tuple n) (i : Fin n) {t : ℝ} (hi : (z i).1 < t) :
    (prior z (z i).1).card < (prior z t).card := by
  apply Finset.card_lt_card
  constructor
  · intro j hj
    exact mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (mem_filter.mp hj).2 hi⟩
  · intro h
    have hk := h (mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)
    exact lt_irrefl _ (mem_filter.mp hk).2

theorem occurs (hs : Step (atoms z) D F)
    (r : Record) (t : ℝ) :
    t ∈ Set.range (F r).2 ↔ ∃ i, (z i).1 = t ∧ z i ∈ D r := by
  have he := congrArg (fun M : Measure ℝ => M {t}) (hs r).2
  simp only [Measure.map_apply measurable_fst (measurableSet_singleton t),
    Measure.restrict_apply (measurable_fst (measurableSet_singleton t)),onTime_count] at he
  rw [atoms_apply] at he
  simp_rw [indicator_apply] at he
  rw [sum_boole,Nat.cast_inj] at he
  have hx := congrArg (fun m : ℕ => 0 < m) he
  simp only [card_pos,Finset.Nonempty,mem_filter,Finset.mem_univ,true_and,
    Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff] at hx
  exact (iff_of_eq hx).symm

end CountingBounds.Solve
end

/-!
# Finite iteration solves the feedback equation on each window
-/

noncomputable section
namespace CountingBounds.Solve
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Compensation Set ProbabilityTheory
open scoped Classical

variable {n : ℕ} {z : Tuple n} {D : Gate} {F : Record → Record}

theorem stable (hs : Step (atoms z) D F) (hc : Causal D)
    (k : ℕ) (r r' : Record) (p : Plane) (hr : (prior z p.1).card ≤ k) :
    p ∈ D (F^[k+1] r) ↔ p ∈ D (F^[k+1] r') := by
  induction k generalizing p with
  | zero =>
    apply hc
    intro t ht
    rw [Function.iterate_one,occurs hs,occurs hs]
    have hx (i : Fin n) (h : (z i).1 = t) : False :=
      Nat.not_lt_zero _ ((prior_lt z i (h.trans_lt ht)).trans_le hr)
    exact ⟨fun ⟨i,hi,_⟩ => (hx i hi).elim,fun ⟨i,hi,_⟩ => (hx i hi).elim⟩
  | succ k ih =>
    apply hc
    intro t ht
    rw [Function.iterate_succ_apply' F (k+1) r,Function.iterate_succ_apply' F (k+1) r',occurs hs,occurs hs]
    apply exists_congr
    intro i
    exact and_congr_right fun h => ih _ (Nat.le_of_lt_succ
      ((prior_lt z i (h.trans_lt ht)).trans_le hr))

def emptyRecord : Record := ⟨0,0⟩

theorem fixed (hs : Step (atoms z) D F) (hc : Causal D) :
    let r := F^[n+2] emptyRecord
    Monotone r.2 ∧ ((atoms z).restrict (D r)).map Prod.fst = onTime r.2 := by
  have he : D (F^[n+2] emptyRecord) = D (F^[n+1] emptyRecord) := by
    rw [Function.iterate_succ_apply]
    ext p
    apply stable hs hc
    simpa only [prior,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_le_card (Finset.filter_subset (fun i => (z i).1 < p.1) Finset.univ))
  dsimp only
  rw [he,Function.iterate_succ_apply']
  exact hs _

end CountingBounds.Solve
end

/-!
# A measurable finite-window solver
-/

noncomputable section
namespace CountingBounds.Solve
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Compensation Set ProbabilityTheory
open scoped Classical

variable {X : Type*} [MeasurableSpace X] {M : X → Measure Plane} {D : X → Gate}

theorem sample_step (hm : Measurable M) (hl : ∀ x, Listed (M x))
    (hd : MeasurableSet {p : (X × Record) × Plane | p.2 ∈ D p.1.1 p.1.2}) :
    ∃ F : X × Record → Record, Measurable F ∧ ∀ x, Step (M x) (D x) (fun r => F (x,r)) := by
  let K := fun p : X × Record => (M p.1).restrict (D p.1 p.2)
  have hd' (p : X × Record) : MeasurableSet (D p.1 p.2) :=
    measurable_prodMk_left hd
  have hfin (x : X) : IsFiniteMeasure (M x) := by
    obtain ⟨n,z,hz⟩ := hl x
    rw [hz]
    infer_instance
  have hK (B : Set Plane) (hb : MeasurableSet B) : Measurable (fun p => K p B) := by
    have hr : Measurable (attach (id : X × Record → X × Record) (fun p => M p.1)) :=
      attach_meas measurable_id (hm.comp measurable_fst) (fun p => hfin p.1)
    have ht := (measurable_snd hb).inter hd
    convert (Measure.measurable_coe ht).comp hr using 1
    funext p
    unfold K
    rw [Measure.restrict_apply hb]
    exact (Measure.map_apply (μ := M p.1) (measurable_prodMk_left (x := p)) ht).symm
  obtain ⟨F,hf,he⟩ := read_sorted hK fun p => (hl p.1).restrict (hd' p)
  exact ⟨F,hf,fun x r => he (x,r)⟩

theorem iterate_meas {F : X × Record → Record} (hf : Measurable F) (n : ℕ) :
    Measurable (fun x => (fun r => F (x,r))^[n] emptyRecord) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact hf.comp (measurable_id.prodMk ih)

theorem finite_solution (hm : Measurable M) (hl : ∀ x, Listed (M x))
    (hd : MeasurableSet {p : (X × Record) × Plane | p.2 ∈ D p.1.1 p.1.2})
    (hc : ∀ x, Causal (D x)) :
    ∃ Y : X → Record, Measurable Y ∧ ∀ x, Monotone (Y x).2 ∧
      ((M x).restrict (D x (Y x))).map Prod.fst = onTime (Y x).2 := by
  obtain ⟨F,hf,hs⟩ := sample_step hm hl hd
  choose n z hz using hl
  have he (x : X) : M x univ = n x := by rw [hz,atoms_mass]
  have hn : Measurable n := by
    apply measurable_to_countable
    intro x
    convert ((Measure.measurable_coe MeasurableSet.univ).comp hm)
        (measurableSet_singleton (n x : ℝ≥0∞)) using 1
    ext y
    simp [he]
  let G := fun p : X × ℕ => (fun r => F (p.1,r))^[p.2+2] emptyRecord
  have hg : Measurable G := measurable_from_prod_countable_left fun k => iterate_meas hf (k+2)
  refine ⟨fun x => G (x,n x),hg.comp (measurable_id.prodMk hn),?_⟩
  intro x
  have h := hs x
  rw [hz] at h ⊢
  exact fixed h (hc x)

end CountingBounds.Solve
end

/-!
# When a finite full-strip solution exists the observed record stabilises
-/

noncomputable section
namespace CountingBounds.Solve
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Compensation Set ProbabilityTheory
open scoped Classical

def Fits (M : Measure Plane) (D : Gate) (r : Record) :=
  Monotone r.2 ∧ (M.restrict (D r)).map Prod.fst = onTime r.2

def Recover (T : ℝ) (M : Measure Plane) : Prop :=
  ∀ B, B ⊆ strip T → MeasurableSet B →
    ∀ (r : Record), Monotone r.2 → (M.restrict B).map Prod.fst = onTime r.2 →
      ∃ (m : ℕ) (z : Tuple m), Ordered 0 T (times z) ∧
        M.restrict B = atoms z ∧ r = record z

variable {T : ℝ} {M : Measure Plane} {D : Gate}

theorem lift_solution (hr : Recover T M) (hs : ∀ r, D r ⊆ strip T)
    (hd : GateBorel D) {r : Record} (h : Fits M D r) :
    ∃ (m : ℕ) (z : Tuple m), IsRecord T D M z ∧ r = record z := by
  obtain ⟨m,z,hz,he,hy⟩ := hr _ (hs r) (hd.section_meas r) r h.1 h.2
  rw [hy] at he
  exact ⟨m,z,⟨hz,he⟩,hy⟩

theorem Recover.restrict (hr : Recover T M) (k : ℕ) :
    Recover T (M.restrict (box T k)) := by
  intro B hb hm r h h'
  rw [Measure.restrict_restrict hm] at h' ⊢
  exact hr _ (inter_subset_left.trans hb) (hm.inter (box_meas T k)) r h h'

theorem stable_solution (hr : Recover T M) (hs : ∀ r, D r ⊆ strip T)
    (hd : GateBorel D) (hc : Causal D)
    {Y : ℕ → Record} (hy : ∀ k, Fits (M.restrict (box T k)) D (Y k))
    {r : Record} (h : Fits M D r) :
    eventualRecord Y = r := by
  obtain ⟨n,z,hz,he⟩ := lift_solution hr hs hd h
  apply eventual_read
  filter_upwards [hz.eventually hd hs] with k hk
  obtain ⟨l,w,hw,he'⟩ := lift_solution (hr.restrict k) hs hd (hy k)
  exact he'.trans ((same_record hc hw hk).trans he.symm)

theorem complete_solution {Y : ℕ → Record} (hr : Recover T M) (hs : ∀ r, D r ⊆ strip T)
    (hd : GateBorel D) (hc : Causal D)
    (hy : ∀ k, Fits (M.restrict (box T k)) D (Y k))
    (hb : ∃ k, ∀ r, D r ⊆ box T k) :
    Fits M D (eventualRecord Y) := by
  obtain ⟨k,hk⟩ := hb
  have h : Fits M D (Y k) := by
    refine ⟨(hy k).1,?_⟩
    have hh := (hy k).2
    rwa [Measure.restrict_restrict_of_subset (hk _)] at hh
  rw [stable_solution hr hs hd hc hy h]
  exact h

end CountingBounds.Solve
end

/-!
# Closure on each fixed raw observation window
-/

noncomputable section
namespace CountingBounds.Solve
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Compensation Set ProbabilityTheory
open scoped Classical

variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {T : ℝ} {N : Γ → Measure Plane} {P : Measure Γ} [IsProbabilityMeasure P]
    {A : S × Record → ℝ → Plane}

def region (T : ℝ) (A : S × Record → ℝ → Plane) (x : Space × S × Γ) :=
  gate T (rateAt (loss A x.1) x.2.1)

/-- A height bound may depend on the seed and the horizon. There is
no measurability requirement on this auxiliary bound. -/
def Bounded (T : ℝ) (A : S × Record → ℝ → Plane) : Prop :=
  ∀ s, ∃ K : ℝ, ∀ r t, t ∈ Ioc 0 T → q (A (s,r) t) ≤ K

set_option maxHeartbeats 650000 in
theorem region_joint (T : ℝ) (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    MeasurableSet {p : ((Space × S × Γ) × Record) × Plane | p.2 ∈ region T A p.1.1 p.1.2} := by
  have hu : Measurable (fun p : ((Space × S × Γ) × Record) × Plane =>
      (p.1.1.1, (p.1.1.2.1,p.1.2),p.2.1)) := by fun_prop
  have hl := (loss_meas ha).comp hu
  exact (measurableSet_Ioc.preimage measurable_snd.fst).inter
    ((measurableSet_lt measurable_const measurable_snd.snd).inter
      (measurableSet_le measurable_snd.snd hl))

omit [MeasurableSpace Γ] [MeasurableSpace S] in
theorem region_cap (hb : Bounded T A) (x : Space × S × Γ) :
    ∃ k, ∀ r, region T A x r ⊆ box T k := by
  obtain ⟨K,hK⟩ := hb x.2.1
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image
    (continuous_q.comp (Drivers.paths x.1)).continuousOn
  obtain ⟨k,hk⟩ := exists_nat_gt (2*B+2*K)
  refine ⟨k,fun r b h => ⟨h.1,h.2.1,le_trans h.2.2 ?_⟩⟩
  have hc : q (signal b.1 x.1) ≤ B := hB ⟨b.1,Ioc_subset_Icc_self h.1,rfl⟩
  have h' : q (A (x.2.1,r) b.1) ≤ K := hK _ _ h.1
  change q (signal b.1 x.1 - A (x.2.1,r) b.1) ≤ (k:ℝ)
  have hq (z a : Plane) : q (z-a) ≤ 2*q z + 2*q a := by
    simp only [q,Prod.fst_sub,Prod.snd_sub]
    nlinarith [sq_nonneg (z.1+a.1),sq_nonneg (z.2+a.2)]
  exact (hq _ _).trans (by linarith)

omit [IsProbabilityMeasure P] in
theorem window (T : ℝ) (hn : Raw P N)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) (k : ℕ) :
    ∃ Y : Space × S × Γ → Record, Measurable Y ∧
      ∀ x, Fits ((version N x.2.2).restrict (box T k)) (region T A x) (Y x) := by
  exact finite_solution
    (restrict_meas (hn.version_meas.comp measurable_snd.snd) (box_meas T k))
    (fun x => version_list (box_meas T k) (box_bound T k) (box_pos T k) x.2.2)
    (region_joint T ha) (fun x => cause T (loss_predictable ha x.1) x.2.1)

end CountingBounds.Solve
end

/-!
# Solving the bounded feedback equation
-/

noncomputable section
namespace CountingBounds.Solve
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Hidden Hidden.Points Hidden.Drivers Compensation Set ProbabilityTheory
open scoped Classical

variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {T : ℝ} {N : Γ → Measure Plane} {P : Measure Γ} [IsProbabilityMeasure P]
    {A : S × Record → ℝ → Plane}

def realizable (N : Γ → Measure Plane) (T : ℝ) (A : S × Record → ℝ → Plane)
    (x : Space × S × Γ) (r : Record) := Fits (N x.2.2) (region T A x) r

variable (μ : Measure Space) (ρ : Measure S)

/-- One measurable function returns the unique solution at every solvable
sample outside a single null set. No a priori measurable selection is used. -/
theorem resolve (T : ℝ) (hn : Raw P N)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) :
    ∃ Y : Space × S × Γ → Record, Measurable Y ∧
      ∀ᵐ x ∂μ.prod (ρ.prod P),
        (∀ r, realizable N T A x r → Y x = r) ∧
        (Bounded T A → realizable N T A x (Y x)) := by
  choose F hm hs using window T hn ha
  refine ⟨fun x => eventualRecord (fun k => F k x),eventual_meas hm,?_⟩
  have hh : ∀ᵐ x ∂μ.prod (ρ.prod P),
      Recover T (N x.2.2) ∧ version N x.2.2 = N x.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae ((hn.lift T).and hn.version_ae))
  filter_upwards [hh] with x hx
  have hsol (k) : Fits ((N x.2.2).restrict (box T k)) (region T A x) (F k x) := by
    rw [←hx.2]
    exact hs k x
  have hl := loss_predictable ha x.1
  have hb : GateBorel (region T A x) := gate_borel T (rate_meas hl x.2.1)
  have hc : Causal (region T A x) := cause T hl x.2.1
  have hr : ∀ r, region T A x r ⊆ strip T := gate_strip _ _
  exact ⟨fun r h => stable_solution hx.1 hr hb hc hsol h,
    fun h => complete_solution hx.1 hr hb hc hsol (region_cap h x)⟩

theorem bounded_solution (hn : Raw P N)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry A))
    (hb : Bounded T A) :
    ∃ Y : Space × S × Γ → Record, Measurable Y ∧
      ∀ᵐ x ∂μ.prod (ρ.prod P), realizable N T A x (Y x) := by
  obtain ⟨Y,hy,hs⟩ := resolve μ ρ T hn ha
  exact ⟨Y,hy,hs.mono fun _ h => h.2 hb⟩

end CountingBounds.Solve
end
