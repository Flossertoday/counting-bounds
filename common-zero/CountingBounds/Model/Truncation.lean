module

public import CountingBounds.Model.Loss

@[expose] public section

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

abbrev trialLaw (μ : Measure Space) (ρ : Measure S) (P : Measure Γ) := μ.prod (ρ.prod P)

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
