module

public import CountingBounds.Summation.Append

@[expose] public section

/-!
# Both starting families supply the free integrability needed for unbounded controls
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
    {μ : Measure Space} [IsProbabilityMeasure μ] {s e b : ℝ} {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

def reset (x : Space) : Space := (0,x.2)

theorem reset_meas : Measurable reset := measurable_const.prodMk measurable_snd

theorem reset_law (p : Measure Plane) [IsProbabilityMeasure p] (W : Measure DriverPath) [SFinite W] :
    (source p W).map reset = zeroLaw W := by
  change (p.prod (W.prod W)).map (Prod.map (fun _ => (0 : Plane)) id) = _
  rw [←Measure.map_prod_map _ _ measurable_const measurable_id,Measure.map_id,Measure.map_const,
    measure_univ,one_smul]

theorem majorize (T : ℝ) (x : Space) :
    Trim.free T x ≤ 2*Trim.free T (reset x) +
      2*(ENNReal.ofReal (q x.1) * ENNReal.ofReal T) := by
  have h := Trim.distance T (reset x) (fun _ => -x.1)
  have he (u : ℝ) : signal u (reset x) - -x.1 = signal u x := by
    simp [signal,reset,add_comm]
  have hq : q (-x.1) = q x.1 := by simp [q]
  simpa only [Trim.free,Probe.spent,he,hq,lintegral_const,Measure.restrict_apply_univ,
    Real.volume_Ioc,sub_zero] using h

theorem general_base (ρ : Measure S) [IsProbabilityMeasure ρ] (P : Measure Γ)
    [IsProbabilityMeasure P] (hw : IsBrownianReal coord W) (ht : 0 ≤ T)
    (hp : (∫⁻ x, ENNReal.ofReal (q x.1) ∂source p W) ≠ ∞) :
    (∫⁻ x, Trim.baseline T x ∂trialLaw (source p W) ρ P) ≠ ∞ := by
  unfold Trim.baseline
  rw [←lintegral_map (Trim.free_meas T) measurable_fst,trialLaw,Measure.map_fst_prod,
    measure_univ,one_smul]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (majorize T))
  refine Trim.finite_double ((Trim.free_meas T).comp reset_meas) ?_ ?_
  · rw [←lintegral_map (Trim.free_meas T) reset_meas,reset_law]
    exact (signal_cost hw ht).trans_ne ENNReal.ofReal_ne_top
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top hp ENNReal.ofReal_ne_top

end CountingBounds.Arrival
end

/-!
# Mixing the initial position without conditioning on a chosen point mass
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
    {μ : Measure Space} [IsProbabilityMeasure μ] {s e b : ℝ} {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

section
variable {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) [SFinite ν]

theorem mix_eq (W : Measure DriverPath) [IsProbabilityMeasure W] (p : Measure Plane)
    {G : Space × Ξ → ℝ≥0∞} (hg : Measurable G) :
    (∫⁻ x, G x ∂(source p W).prod ν) =
    ∫⁻ y, ∫⁻ x, G x ∂(source (Measure.dirac y) W).prod ν ∂p := by
  have hξ := hg.lintegral_prod_right' (ν := ν)
  rw [lintegral_prod _ hg.aemeasurable,lintegral_prod _ hξ.aemeasurable]
  exact lintegral_congr fun y => by
    rw [lintegral_prod _ hg.aemeasurable,lintegral_prod _ hξ.aemeasurable,lintegral_dirac]

theorem full (W : Measure DriverPath) [IsProbabilityMeasure W] (p : Measure Plane)
    {R : Space × Ξ → Prop} (hr : ∀ᵐ x ∂(source p W).prod ν, R x) :
    ∀ᵐ y ∂p, ∀ᵐ x ∂(source (Measure.dirac y) W).prod ν, R x := by
  obtain ⟨B,hB,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hr)
  let F := B.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator hm
  have hu : (∫⁻ x, F x ∂(source p W).prod ν) = 0 := by
    rw [show F = B.indicator (fun _ => (1:ℝ≥0∞)) from rfl,lintegral_indicator_const hm,h0,mul_zero]
  have hl := hf.lintegral_prod_right' (ν := ν)
  have h := (lintegral_eq_zero_iff (hl.lintegral_prod_right' (ν := W.prod W))).mp
    ((lintegral_prod _ hl.aemeasurable).symm.trans
      ((lintegral_prod _ hf.aemeasurable).symm.trans hu))
  filter_upwards [h] with y hy
  apply ae_iff.mpr
  apply measure_mono_null hB
  have he : (∫⁻ x, F x ∂(source (Measure.dirac y) W).prod ν) = 0 := by
    rw [lintegral_prod _ hf.aemeasurable,lintegral_prod _ hl.aemeasurable,lintegral_dirac]
    exact hy
  simpa only [F,lintegral_indicator_const hm,one_mul] using he

end

end CountingBounds.Arrival
end

/-!
# Testing the actual prefix law starting at any independent prior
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
    {μ : Measure Space} [IsProbabilityMeasure μ] {s e b : ℝ} {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

theorem covered (μ : Measure Space) (ρ : Measure S) (hn : Raw P N) (t : ℝ) :
    ∀ᵐ x ∂trialLaw μ ρ P, Solve.Recover t (N x.2.2) :=
  Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (hn.lift t))

end CountingBounds.Arrival
end

/-!
# Mass and loss of the prefixes are the actual probability and expected rate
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
    {μ : Measure Space} [IsProbabilityMeasure μ] {s e b : ℝ} {f : ℕ → ℝ} {k l : ℝ → ℝ}
    {A : S × Record → ℝ → Plane}
variable {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
open Early
open Trim (trialLaw)
variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

def rateTest (A : S × Record → ℝ → Plane) (t : ℝ) (z : (S × Record) × Space) :=
  ENNReal.ofReal (rate (A z.1) t z.2)

theorem rateTest_meas (ha : Measurable[Canonical.predictable S] (Function.uncurry A)) (t : ℝ) :
    Measurable (rateTest A t) :=
  (measurable_q.comp (((Cluster.read_signal t).comp measurable_snd).sub
    ((ha.mono Canonical.predictable_le le_rfl).comp (measurable_fst.prodMk measurable_const)))).ennreal_ofReal

end CountingBounds.Arrival
end
