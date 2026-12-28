module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

/-!
# The planar potential as a supremum over bounded tests
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory
open scoped ENNReal

def Test (φ : ℂ → ℝ≥0∞) : Prop :=
  Measurable φ ∧ (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ z, φ z ≤ C) ∧
    (∫⁻ z, φ z ^ 2) ≤ ENNReal.ofReal (2 * Real.pi)

def H (ν : Measure ℂ) : ℝ≥0∞ :=
  ⨆ φ, ⨆ (_ : Test φ), ∫⁻ z, φ z ∂ν

variable {ν : Measure ℂ} {C : ℝ≥0∞} {φ : ℂ → ℝ≥0∞}

theorem test_le_H (ν : Measure ℂ) (hφ : Test φ) : (∫⁻ z, φ z ∂ν) ≤ H ν :=
  le_iSup₂_of_le φ hφ le_rfl

theorem H_le (h : ∀ φ, Test φ → (∫⁻ z, φ z ∂ν) ≤ C) : H ν ≤ C :=
  iSup₂_le h

end CountingBounds.Paper
end

/-!
# Norm and measurability of the planar potential

Truncating and normalizing the density recovers the full squared norm, including
the infinite case. Ball averages give a jointly measurable version of the
density without a common bound on the masses of the measures.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Filter Metric ProbabilityTheory
open scoped ENNReal Topology

variable {ν : Measure ℂ} {C : ℝ≥0∞} {φ : ℂ → ℝ≥0∞}

private theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  simpa only [Nat.cast_ofNat, one_div] using ENNReal.rpow_inv_natCast_pow
    (n := 2) (by decide) x

variable [IsFiniteMeasure ν]

private theorem upper (hν : ν ≪ volume) :
    H ν ≤ (ENNReal.ofReal (2 * Real.pi) * ∫⁻ z, ν.rnDeriv volume z ^ 2) ^ (1 / 2 : ℝ) := by
  apply H_le
  intro φ hφ
  have h2 : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume h2
    (ν.measurable_rnDeriv volume).aemeasurable hφ.1.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two, lintegral_rnDeriv_mul hν hφ.1.aemeasurable] at h
  rw [mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact h.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hφ.2.2 (by norm_num)))

private theorem truncated (hν : ν ≪ volume) (hg : Measurable φ)
    (hle : ∀ z, φ z ≤ ν.rnDeriv volume z) (hb : ∀ z, φ z ≤ C) (hc : C ≠ ∞) :
    ENNReal.ofReal (2 * Real.pi) * (∫⁻ z, φ z ^ 2) ≤ H ν ^ 2 := by
  let D := ∫⁻ z, φ z ^ 2
  let B := ENNReal.ofReal (2 * Real.pi)
  have hd : D ≠ ∞ := by
    have hp : D ≤ ∫⁻ z, C * ν.rnDeriv volume z := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [sq]
      exact mul_le_mul' (hb z) (hle z)
    rw [lintegral_const_mul _ (ν.measurable_rnDeriv _), Measure.lintegral_rnDeriv hν] at hp
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (measure_ne_top _ _)) hp
  change B * D ≤ _
  by_cases hz : D = 0
  · simp [hz]
  let c := (B / D) ^ (1 / 2 : ℝ)
  have hfin : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top hz)
  have hnorm : c ^ 2 * D = B := by
    rw [show c ^ 2 = B / D from half_sq _, ENNReal.div_mul_cancel hz hd]
  have ht : Test (fun z => c * φ z) := by
    refine ⟨measurable_const.mul hg, ⟨c * C, ENNReal.mul_ne_top hfin hc,
      fun z => mul_le_mul' le_rfl (hb z)⟩, ?_⟩
    simp only [mul_pow, lintegral_const_mul _ (hg.pow_const (2 : ℕ))]
    exact hnorm.le
  have hl : c * D ≤ H ν := by
    refine le_trans ?_ (test_le_H ν ht)
    rw [← lintegral_rnDeriv_mul hν ht.1.aemeasurable]
    unfold D
    rw [← lintegral_const_mul c (hg.pow_const (2 : ℕ))]
    apply lintegral_mono
    intro z
    dsimp only
    rw [sq, mul_left_comm c]
    exact mul_le_mul' (hle z) le_rfl
  calc
    B * D = (c * D) ^ 2 := by rw [mul_pow, sq D, ← mul_assoc, hnorm]
    _ ≤ H ν ^ 2 := pow_le_pow_left' hl _

theorem H_eq (hν : ν ≪ volume) :
    H ν = (ENNReal.ofReal (2 * Real.pi) * ∫⁻ z, ν.rnDeriv volume z ^ 2) ^ (1 / 2 : ℝ) := by
  refine le_antisymm (upper hν) ?_
  rw [one_div, ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
  let g := fun (n : ℕ) (z : ℂ) => ν.rnDeriv volume z ⊓ (n : ℝ≥0∞)
  have hm (n : ℕ) : Measurable (g n) := (ν.measurable_rnDeriv volume).inf measurable_const
  have hmono : Monotone (fun n z => g n z ^ 2) :=
    fun _ _ hij z => pow_le_pow_left' (inf_le_inf_left _ (Nat.cast_le.mpr hij)) _
  have he (z : ℂ) : ν.rnDeriv volume z ^ 2 = ⨆ n, g n z ^ 2 := by
    rw [← ENNReal.iSup_pow]
    simp [g, ← inf_iSup_eq, ENNReal.iSup_natCast]
  simp_rw [he]
  rw [lintegral_iSup (fun n => (hm n).pow_const (2 : ℕ)) hmono, ENNReal.mul_iSup]
  exact iSup_le fun n => truncated hν (hm n) (fun _ => inf_le_left)
    (fun _ => inf_le_right) (ENNReal.natCast_ne_top n)

theorem H_sq (hν : ν ≪ volume) :
    H ν ^ 2 = ENNReal.ofReal (2 * Real.pi) * ∫⁻ z, ν.rnDeriv volume z ^ 2 := by
  rw [H_eq hν, half_sq]

variable {X : Type*} [MeasurableSpace X] {f : X → Measure ℂ}

private theorem ratio_meas (hf : Measurable f) (hfin : ∀ x, IsFiniteMeasure (f x)) (r : ℝ) :
    Measurable (fun p : X × ℂ => f p.1 (closedBall p.2 r) / volume (closedBall p.2 r)) := by
  let κ : Kernel (X × ℂ) ℂ := ⟨fun p => f p.1, hf.comp measurable_fst⟩
  let S := {p : (X × ℂ) × ℂ | dist p.2 p.1.2 ≤ r}
  have hs : MeasurableSet S :=
    measurableSet_le (measurable_snd.dist measurable_fst.snd) measurable_const
  exact (Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hs (fun p => hfin p.1)).div
    (measurable_measure_prodMk_left (ν := volume) hs)

theorem H_meas (hf : Measurable f) (hfin : ∀ x, IsFiniteMeasure (f x))
    (hac : ∀ x, f x ≪ volume) : Measurable (fun x => H (f x)) := by
  let r := fun n : ℕ => (1 : ℝ) / (n + 1)
  have hr : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => show 0 < (1 : ℝ) / (n + 1) by positivity
  let d := fun (x : X) (z : ℂ) => liminf (fun n =>
    f x (closedBall z (r n)) / volume (closedBall z (r n))) atTop
  have hd : Measurable (Function.uncurry d) :=
    Measurable.liminf fun n => ratio_meas hf hfin (r n)
  have he (x : X) : H (f x) =
      (ENNReal.ofReal (2 * Real.pi) * ∫⁻ z, d x z ^ 2) ^ (1 / 2 : ℝ) := by
    have := hfin x
    rw [H_eq (hac x)]
    congr 2
    apply lintegral_congr_ae
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv (f x) volume] with z hz
    exact congrArg (· ^ 2) (hz.comp hr).liminf_eq.symm
  simp_rw [he]
  exact (measurable_const.mul (hd.pow_const (2 : ℕ)).lintegral_prod_right).pow_const _

end CountingBounds.Paper
end
