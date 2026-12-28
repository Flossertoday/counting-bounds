module

public import CountingBounds.Paper.Diagonal
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-!
# The normalized endpoint law and its size-biased update

Normalization is used only to read the local inequalities as statements
about probabilities. All the integrated estimates work at arbitrary mass.
-/

noncomputable section
namespace CountingBounds.Paper
open Real MeasureTheory PairTest
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℝ} {x : Ω → ℂ} {Q : Measure ℂ}

def posteriorLaw (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) :=
  (ENNReal.ofReal (amount μ w))⁻¹ • imageLaw μ w x

theorem image_mass (hx : Measurable x) (hi : Integrable w μ)
    (hp : ∀ ω, 0 ≤ w ω) :
    imageLaw μ w x Set.univ = ENNReal.ofReal (amount μ w) := by
  rw [imageLaw, Measure.map_apply hx MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, amount,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]

theorem posterior_probability (h : Sample μ w x) (hm : 0 < amount μ w) :
    IsProbabilityMeasure (posteriorLaw μ w x) := by
  constructor
  rw [posteriorLaw, smul_apply, smul_eq_mul, image_mass h.coord h.plain h.pos,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top]

theorem posterior_tests (h : Tests μ w x) (hm : 0 < amount μ w) :
    Tests (posteriorLaw μ w x) (fun _ => 1) id := by
  have ht : (ENNReal.ofReal (amount μ w))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  have hf : ∀ᵐ ω ∂μ, ENNReal.ofReal (w ω) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  refine ⟨⟨measurable_const, measurable_id, fun _ => zero_le_one, ?_⟩, ?_⟩
  · simp only [id_eq, one_mul, posteriorLaw, imageLaw]
    refine Integrable.smul_measure ?_ ht
    rw [integrable_map_measure cap_meas.aestronglyMeasurable h.1.coord.aemeasurable,
      integrable_withDensity_iff_integrable_smul' h.1.weight.ennreal_ofReal hf]
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (h.1.pos _), smul_eq_mul] using
      h.1.finite
  intro φ hφ hp
  simp only [one_mul, id_eq, posteriorLaw, imageLaw]
  rw [integral_smul_measure, smul_eq_mul, integral_map h.1.coord.aemeasurable
    hφ.1.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
      h.1.weight.ennreal_ofReal hf]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (h.1.pos _)]
  exact mul_nonneg ENNReal.toReal_nonneg (h.2 φ hφ hp)

/-- The normalized expected count intensity in probe coordinates. -/
def R (Q : Measure ℂ) := ∫ z, size z ∂Q

def afterClick (Q : Measure ℂ) : Measure ℂ :=
  (ENNReal.ofReal (R Q))⁻¹ • Q.withDensity (fun z => ENNReal.ofReal (size z))

theorem H_homogeneous (c : ℝ≥0∞) (Q : Measure ℂ) : H (c • Q) = c * H Q := by
  simp only [H, ENNReal.mul_iSup, lintegral_smul_measure, smul_eq_mul]

theorem image_identity (Q : Measure ℂ) : imageLaw Q (fun _ => 1) id = Q := by
  simp [imageLaw, withDensity_const]

theorem struck_identity (Q : Measure ℂ) :
    imageLaw Q (struck (fun _ => 1) id) id =
      Q.withDensity (fun z => ENNReal.ofReal (size z)) := by
  simp [imageLaw, struck]

theorem after_probability (hi : Integrable size Q) (hp : 0 < R Q) :
    IsProbabilityMeasure (afterClick Q) := by
  constructor
  rw [afterClick, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ size_pos)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

theorem after_height (hp : 0 < R Q) :
    (H (imageLaw Q (struck (fun _ => 1) id) id)).toReal =
      R Q * (H (afterClick Q)).toReal := by
  rw [struck_identity, afterClick, H_homogeneous, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le, mul_inv_cancel_left₀ hp.ne']

end CountingBounds.Paper
end

/-!
# Equations (8)–(10) for a probability law

The diagonal is uniquely determined by the law, even when the latter
was obtained by mixing likelihoods. Both norms are identified with the
integrals of squared area densities.
-/

noncomputable section
attribute [local instance 2000] FiniteDimensional.rclike_to_real
namespace CountingBounds.Paper
open Real MeasureTheory PairTest
open scoped ENNReal

def S (Q : Measure ℂ) : ℝ := (H Q).toReal

def m (Q : Measure ℂ) := peak Q (fun _ => 1) id

def d (Q : Measure ℂ) := deficit Q (fun _ => 1) id

def areaNorm (Q : Measure ℂ) : Prop :=
  Q ≪ volume ∧ H Q ≠ ∞ ∧
    ENNReal.ofReal (S Q ^ 2) = ENNReal.ofReal (2 * π) * ∫⁻ z, Q.rnDeriv volume z ^ 2

/-- The two-copy bounds in coordinates based at the current probe. -/
def ProjectionBounds (Q : Measure ℂ) : Prop :=
  IsProbabilityMeasure Q ∧ IsProbabilityMeasure (afterClick Q) ∧
  areaNorm Q ∧ areaNorm (afterClick Q) ∧ Integrable size Q ∧ 1 ≤ R Q ∧
  (∃! p, Diagonal Q (fun _ => 1) id p) ∧
  m Q ≤ S Q ∧ S Q ≤ 1 ∧
  R Q ^ 2 * S (afterClick Q) ^ 2 ≤ R Q ^ 2 - d Q ^ 2 / 2 ∧
  ∀ z ∈ Set.Icc (0 : ℝ) 1, R Q * S (afterClick Q) - S Q ≤ D z * R Q - A z

variable {Q : Measure ℂ}

theorem area_norm [IsFiniteMeasure Q] (ha : Q ≪ volume) (hf : H Q ≠ ∞) : areaNorm Q := by
  refine ⟨ha,hf,?_⟩
  rw [S, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf, H_sq ha]

theorem probability_bounds [IsProbabilityMeasure Q] (ha : Q ≪ volume)
    (h : Tests Q (fun _ => 1) id) : ProjectionBounds Q := by
  have hi : Integrable size Q := by simpa using h.1.test_int small_size
  have hM : amount Q (fun _ => 1) = 1 := by simp [amount]
  have he : energy Q (fun _ => 1) id = R Q := by simp [energy,R]
  have hr : 1 ≤ R Q := by simpa [R] using lift_mass_le h
  have hp := zero_lt_one.trans_le hr
  have := after_probability hi hp
  have hc := norm_cap h
  rw [image_identity,hM] at hc
  have hk := click_cap h
  rw [struck_identity] at hk
  have ha' : afterClick Q ≪ volume :=
    Measure.smul_absolutelyContinuous.trans ((withDensity_absolutelyContinuous _ _).trans ha)
  have hf : H (afterClick Q) ≠ ∞ := by
    rw [afterClick, H_homogeneous]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk)
  refine ⟨inferInstance, inferInstance, area_norm ha (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc),
    area_norm ha' hf, hi,hr,?_,?_,?_,?_,?_⟩
  · obtain ⟨p,hp'⟩ := diagonal_exists h
    exact ⟨p,hp',fun _ hq => hq.unique hp' h.1⟩
  · simpa only [image_identity,m,S] using peak_le h
  · simpa [S] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  · have hl := projection_loss h
    rw [after_height hp, mul_pow, he] at hl
    exact le_sub_iff_add_le.mpr hl
  intro z hz
  have hl := single_scale h hz.1 hz.2
  rw [after_height hp,image_identity,hM,mul_one,he] at hl
  exact hl

theorem posterior_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℝ} {x : Ω → ℂ} (h : Tests μ w x) (ha : μ.map x ≪ volume)
    (hm : 0 < amount μ w) : ProjectionBounds (posteriorLaw μ w x) := by
  have := posterior_probability h.1 hm
  refine probability_bounds ?_ (posterior_tests h hm)
  exact Measure.smul_absolutelyContinuous.trans
    (((withDensity_absolutelyContinuous _ _).map h.1.coord).trans ha)

end CountingBounds.Paper
end
