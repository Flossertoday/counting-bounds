module

public import CountingBounds.Paper.Dual
public import CountingBounds.Gaussian.Tilt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# A symmetric approximation to the cost of silence

On each interval the same command is used at both ends. The normalizing
factor 1+h in the backwards test tends to the exponential on a full mesh.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Hidden
open scoped ENNReal

def meshWidth (s t : ℝ) (n : ℕ) := (t - s) / ((n : ℝ) + 1)

def meshCost (s h : ℝ) (c : ℕ → ℂ) (X : ℝ → ℂ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, h / 2 * (‖X (s + j * h) - c j‖ ^ 2 +
    ‖X (s + (j * h + h)) - c j‖ ^ 2)

def meshStep (h : ℝ) (c : ℂ) (φ : ℂ → ℝ≥0∞) (x : ℂ) :=
  ENNReal.ofReal (1+h) * (∫⁻ d, ex (-(h / 2 * (‖x-c‖ ^ 2 + ‖x+d-c‖ ^ 2))) *
    φ (x+d) ∂ShiftTest.circ h)

end CountingBounds.Paper
end

/-!
# Cell averages for measurable commands

One command per cell works for every continuous path. Jensen's inequality
bounds each endpoint cost by an integral over that cell.
-/

noncomputable section
namespace CountingBounds.Paper
open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem cell_average_le {l r : ℝ} {a : ℝ → ℂ} {g : ℝ → ℝ} (hlr : l < r)
    (ha : IntegrableOn a (Ioc l r)) (hg : IntegrableOn g (Ioc l r))
    (x : ℂ) (hx : ∀ u ∈ Ioc l r, ‖x - a u‖ ^ 2 ≤ g u) :
    (r - l) * ‖x - ⨍ u in Ioc l r, a u‖ ^ 2 ≤ ∫ u in Ioc l r, g u := by
  let d := ‖x - ⨍ u in Ioc l r, a u‖
  have hfin : volume (Ioc l r) ≠ ∞ := by simp [Real.volume_Ioc]
  have hn := norm_integral_le_integral_norm (μ := volume.restrict (Ioc l r)) (fun u => x - a u)
  rw [integral_sub (integrable_const _) ha, setIntegral_const, ← measure_smul_setAverage a hfin,
    ← smul_sub, Real.volume_real_Ioc_of_le hlr.le, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr hlr.le)] at hn
  have hb : (∫ u in Ioc l r, 2*d * ‖x - a u‖) ≤ ∫ u in Ioc l r, d^2 + g u := by
    refine setIntegral_mono_on (((integrable_const x).sub ha).norm.const_mul _)
      ((integrable_const _).add hg) measurableSet_Ioc (fun u hu => ?_)
    nlinarith only [hx u hu, sq_nonneg (d - ‖x - a u‖)]
  rw [integral_const_mul, integral_add (integrable_const _) hg, setIntegral_const,
    Real.volume_real_Ioc_of_le hlr.le, smul_eq_mul] at hb
  linarith only [(mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*d by unfold d; positivity)).trans hb]

private theorem cell_error {x y z : ℂ} {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : dist x y < δ) :
    ‖x - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 + δ * (2 + ‖y - z‖ ^ 2) := by
  have hle : ‖x - z‖ ≤ δ + ‖y - z‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (dist_triangle _ _ _).trans (add_le_add_left h.le _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
  nlinarith only [mul_nonneg hd.le (sq_nonneg (‖y - z‖ - 1)),
    mul_le_mul_of_nonneg_left hd' hd.le]

private def cellCommand (s h : ℝ) (a : ℝ → ℂ) (j : ℕ) :=
  ⨍ u in Ioc (s + j*h) (s + (j*h + h)), a u

private theorem mesh_integral_bound {s t h : ℝ} {n : ℕ} {X a : ℝ → ℂ} {g : ℝ → ℝ}
    (hh : 0 < h) (ht : s + n*h = t)
    (ha : IntegrableOn a (Ioc s t)) (hg : IntegrableOn g (Ioc s t))
    (hdom : ∀ v ∈ Icc s t, ∀ u ∈ Ioc s t, dist v u ≤ h → ‖X v - a u‖ ^ 2 ≤ g u) :
    meshCost s h (cellCommand s h a) X n ≤ ∫ u in Ioc s t, g u := by
  let q (j : ℕ) := s + j*h
  have hz : q 0 = s := by simp [q]
  have he : q n = t := ht
  have hm : Monotone q := by
    intro i j hij
    unfold q
    gcongr
  have hs (j : ℕ) : s ≤ q j := hz ▸ hm (Nat.zero_le j)
  have hu (j : ℕ) (hj : j < n) : q (j+1) ≤ t := (hm (show j+1 ≤ n from hj)).trans_eq he
  have hsub (j : ℕ) (hj : j < n) : Ioc (q j) (q (j+1)) ⊆ Ioc s t :=
    Ioc_subset_Ioc (hs j) (hu j hj)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := q) (n := n)
    (μ := volume) (f := g) (fun j hj =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hm (Nat.le_succ j))).mpr
        (hg.mono_set (hsub j hj)))
  rw [hz, he, intervalIntegral.integral_of_le ((hs n).trans_eq he)] at hsum
  rw [← hsum, meshCost]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hjn := Finset.mem_range.mp hj
  have hjq : q (j+1) = s + (j*h + h) := by simp [q, add_mul]
  have hlen : q (j+1) - q j = h := by rw [hjq]; unfold q; ring
  have hlt := sub_pos.mp (hlen.symm ▸ hh : 0 < q (j+1) - q j)
  have hb := hu j hjn
  have hi := hsub j hjn
  have hcost (v : ℝ) (hv : v ∈ Icc (q j) (q (j+1))) :
      h * ‖X v - cellCommand s h a j‖ ^ 2 ≤ ∫ u in Ioc (q j) (q (j+1)), g u := by
    have e := cell_average_le hlt (ha.mono_set hi) (hg.mono_set hi) (X v) (fun u hmem =>
      hdom v ⟨(hs j).trans hv.1, hv.2.trans hb⟩ u (hi hmem) (by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [hmem.1, hmem.2, hv.1, hv.2]))
    rw [hlen, hjq] at e
    rw [hjq]
    exact e
  have hl := hcost (q j) ⟨le_rfl, hlt.le⟩
  have hr := hcost (q (j+1)) ⟨hlt.le, le_rfl⟩
  rw [intervalIntegral.integral_of_le hlt.le, ← hjq]
  change h / 2 * (‖X (q j) - _‖ ^ 2 + _) ≤ _
  linarith only [hl, hr]

/-- The commands are chosen before the path and the tolerance. -/
theorem mesh_exists {s t : ℝ} {a : ℝ → ℂ} (hst : s < t) (ha : Measurable a)
    (hi : IntegrableOn (fun u => ‖a u‖ ^ 2) (Ioc s t)) :
    ∃ c : ℕ → ℕ → ℂ, ∀ X : ℝ → ℂ, Continuous X → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, meshCost s (meshWidth s t n) (c n) X (n+1) ≤
        (∫ u in Ioc s t, ‖X u - a u‖ ^ 2) + ε := by
  refine ⟨fun n => cellCommand s (meshWidth s t n) a, ?_⟩
  intro X hX ε hε
  have ha₂ : MemLp a 2 (volume.restrict (Ioc s t)) :=
    (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr hi
  have hX₂ : MemLp X 2 (volume.restrict (Ioc s t)) :=
    (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr
      (hX.norm.pow 2).integrableOn_Ioc
  let f (u : ℝ) := ‖X u - a u‖ ^ 2
  have hf : IntegrableOn f (Ioc s t) := (hX₂.sub ha₂).norm.integrable_sq
  let b (u : ℝ) := 2 + f u
  have hb : IntegrableOn b (Ioc s t) := (integrable_const _).add hf
  have hd := sub_pos.mpr hst
  have hB : 0 < ∫ u in Ioc s t, b u := by
    unfold b
    rw [integral_add (integrable_const _) hf, setIntegral_const,
      Real.volume_real_Ioc_of_le hst.le, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  let δ := min 1 (ε / ∫ u in Ioc s t, b u)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hB)
  obtain ⟨η, hη, hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc s t) hX.continuousOn) _ hδ
  have hlim : Tendsto (meshWidth s t) atTop (𝓝 0) := by
    have hx : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simp only [Nat.cast_add, Nat.cast_one] at hx
    exact tendsto_const_nhds.div_atTop hx
  filter_upwards [hlim.eventually_lt_const hη] with n hn
  have hw : 0 < meshWidth s t n := by unfold meshWidth; positivity
  have he : s + (↑(n+1 : ℕ) : ℝ) * meshWidth s t n = t := by
    rw [Nat.cast_add, Nat.cast_one, meshWidth, mul_div_cancel₀ _ (by positivity), add_sub_cancel]
  have hg : IntegrableOn (fun u => f u + δ * b u) (Ioc s t) := hf.add (hb.const_mul _)
  refine (mesh_integral_bound hw he (ha₂.integrable (by norm_num)) hg ?_).trans ?_
  · intro v hv u hu huv
    exact cell_error hδ (min_le_left _ _) (hm v hv u (Ioc_subset_Icc_self hu) (huv.trans_lt hn))
  · rw [integral_add hf (hb.const_mul δ), integral_const_mul]
    exact add_le_add_right ((le_div_iff₀ hB).mp (min_le_right _ _)) _

end CountingBounds.Paper
end

/-!
# Backward iteration of symmetric steps along Brownian paths

At each mesh point the past weight and current position are jointly
independent of the next increment. This allows arbitrary nonnegative
past weights, including ones with infinite integral.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory ProbabilityTheory Hidden Hidden.Drivers Polar
open scoped ENNReal

private theorem meshCost_read {m : MeasurableSpace Space} (s h : ℝ) (c : ℕ → ℂ) (n : ℕ)
    (hm : ∀ j : ℕ, j ≤ n → Measurable[m] (signal (s + j*h))) :
    Measurable[m] (fun ω : Space => meshCost s h c (fun u => pack (signal u ω)) n) := by
  unfold meshCost
  apply Finset.measurable_fun_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h₁ := pack_meas.comp (hm j hj'.le)
  have h₂ := pack_meas.comp (hm (j+1) hj')
  rw [Nat.cast_succ, add_mul, one_mul] at h₂
  exact measurable_const.mul (((h₁.sub measurable_const).norm.pow_const 2).add
    ((h₂.sub measurable_const).norm.pow_const 2))

theorem meshCost_meas (s h : ℝ) (c : ℕ → ℂ) (n : ℕ) :
    Measurable (fun ω : Space => meshCost s h c (fun u => pack (signal u ω)) n) :=
  meshCost_read s h c n fun _ _ => (Drivers.read _).mono (memo_meas _).comap_le le_rfl

variable {W : Measure DriverPath} [IsProbabilityMeasure W]
  (hw : IsBrownianReal coord W) (p : Measure Plane) [IsProbabilityMeasure p]
  {s h : ℝ}

include hw in
private theorem mesh_last (hs : 0 ≤ s) (hh : 0 < h)
    {w : Space → ℝ≥0∞} (hwgt : Measurable[past s] w)
    {f : ℂ × ℂ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (1+h) * (∫⁻ ω, w ω * f (pack (signal s ω), pack (signal (s+h) ω))
      ∂source p W) =
    ∫⁻ ω, w ω * (ENNReal.ofReal (1+h) * ∫⁻ d,
      f (pack (signal s ω), pack (signal s ω) + d) ∂ShiftTest.circ h) ∂source p W := by
  let X := fun ω => (w ω, pack (signal s ω))
  let Y := fun ω => signal (s+h) ω - signal s ω
  let F := fun q : (ℝ≥0∞ × ℂ) × Plane => q.1.1 * f (q.1.2, q.1.2 + pack q.2)
  have hx : Measurable[past s] X := hwgt.prodMk (pack_meas.comp (Drivers.read s))
  have hx' := hx.mono (memo_meas s).comap_le le_rfl
  have hy : Measurable Y := ((Drivers.read _).mono (memo_meas _).comap_le le_rfl).sub
    ((Drivers.read _).mono (memo_meas _).comap_le le_rfl)
  have hi : IndepFun X Y (source p W) := indep_of_indep_of_le_left
    (Drivers.indep hw p hs hh) hx.comap_le
  have hm : Measurable F := measurable_fst.fst.mul (hf.comp
    (measurable_fst.snd.prodMk (measurable_fst.snd.add (pack_meas.comp measurable_snd))))
  have he (ω : Space) : F (X ω,Y ω) =
      w ω * f (pack (signal s ω), pack (signal (s+h) ω)) := by
    simp [F, X, Y]
  simp_rw [← he]
  rw [← lintegral_map hm (hx'.prodMk hy), hi.map_prod_eq_prod_map_map
    hx'.aemeasurable hy.aemeasurable, lintegral_prod _ hm.aemeasurable,
    lintegral_map hm.lintegral_prod_right' hx', show (source p W).map Y = heat h from
      Drivers.inc hw p hs hh, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  dsimp only [F, X, ShiftTest.circ]
  rw [lintegral_map (by fun_prop) pack_meas, lintegral_const_mul _ (by fun_prop),
    mul_left_comm]

include hw in
theorem mesh_chain (hs : 0 ≤ s) (hh : 0 < h) (n : ℕ) (c : ℕ → ℂ)
    {L : Space → ℝ≥0∞} (hL : Measurable[past s] L)
    {φ : ℂ → ℝ≥0∞} (hφ : Test φ)
    (hstep : ∀ ψ, Test ψ → ∀ z, Test (meshStep h z ψ)) :
    ∃ ψ, Test ψ ∧ ENNReal.ofReal (1+h) ^ n *
      (∫⁻ ω, L ω * ex (-(meshCost s h c (fun u => pack (signal u ω)) n)) *
        φ (pack (signal (s + n*h) ω)) ∂source p W) =
      ∫⁻ ω, L ω * ψ (pack (signal s ω)) ∂source p W := by
  induction n generalizing φ with
  | zero => exact ⟨φ, hφ, by simp [meshCost]⟩
  | succ n ih =>
    obtain ⟨ψ, hψ, he⟩ := ih (hstep φ hφ (c n))
    refine ⟨ψ, hψ, ?_⟩
    have ht : s ≤ s + n*h := le_add_of_nonneg_right (by positivity)
    let w := fun ω => L ω * ex (-(meshCost s h c (fun u => pack (signal u ω)) n))
    have hwgt : Measurable[past (s + n*h)] w := by
      refine (hL.mono (past_mono ht) le_rfl).mul
        (measurable_ex.comp (meshCost_read s h c n ?_).neg)
      intro j hj
      exact (Drivers.read _).mono (past_mono
        (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le) _)) le_rfl
    let f := fun z : ℂ × ℂ =>
      ex (-(h / 2 * (‖z.1-c n‖ ^ 2 + ‖z.2-c n‖ ^ 2))) * φ z.2
    have hf : Measurable f := by
      have := hφ.1
      unfold f
      fun_prop
    have split (ω : Space) :
        L ω * ex (-(meshCost s h c (fun u => pack (signal u ω)) (n+1))) *
          φ (pack (signal (s + ↑(n+1 : ℕ)*h) ω)) =
        w ω * f (pack (signal (s + n*h) ω), pack (signal (s + n*h + h) ω)) := by
      simp only [w, f, meshCost, Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul,
        add_assoc, neg_add, ex_add, mul_assoc]
    simp_rw [split]
    rw [pow_succ, mul_assoc, mesh_last hw p (hs.trans ht) hh hwgt hf]
    exact he

end CountingBounds.Paper
end

/-!
# Gaussian row bound for the symmetric mesh

Completing the square gives a Gaussian of mass one with variance parameter
h/D, where D = 1 + h + h²/2. The remaining quadratic improves the bound.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Real Hidden ShiftTest
open scoped ENNReal

private theorem mesh_square {h D : ℝ} (hh : 0 < h) (hD : D = 1+h+h^2/2) (x z : ℂ) :
    -(1/h) * ‖z-x‖ ^ 2 + -(h / 2 * (‖x‖ ^ 2 + ‖z‖ ^ 2)) + -‖z‖ ^ 2 =
      -((1 + h^3/(4*D)) * ‖x‖ ^ 2) + -(1/(h/D)) * ‖z-D⁻¹ • x‖ ^ 2 := by
  have hd : 0 < D := by rw [hD]; positivity
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  rw [hD]
  ring

private theorem mesh_gauss_mass {v : ℝ} (hv : 0 < v) (u : ℂ) :
    (∫⁻ z, ShiftTest.gauss v (z-u)) = 1 := by
  have : IsProbabilityMeasure (heat v) := by
    rw [←Drivers.gaussian_product hv]
    infer_instance
  have : IsProbabilityMeasure (circ v) :=
    (Measure.isProbabilityMeasure_map_iff Polar.pack_meas.aemeasurable).mpr inferInstance
  have he : circ v Set.univ = 1 := measure_univ
  rw [lintegral_sub_right_eq_self (ShiftTest.gauss v) u]
  rwa [circ_density,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he

theorem mesh_ground {h : ℝ} (hh : 0 < h) (x : ℂ) :
    (∫⁻ z : ℂ, (ShiftTest.gauss h (z-x) * ex (-(h / 2 * (‖x‖ ^ 2 + ‖z‖ ^ 2)))) *
      ex (-‖z‖ ^ 2)) ≤ ENNReal.ofReal ((1+h)⁻¹) * ex (-‖x‖ ^ 2) := by
  let D := 1+h+h^2/2
  have hd : 0 < D := by unfold D; positivity
  calc
    _ = ENNReal.ofReal D⁻¹ * ex (-((1 + h^3/(4*D)) * ‖x‖ ^ 2)) := by
      have hm := mesh_gauss_mass (show 0 < h/D by positivity) (D⁻¹ • x)
      have hc : ENNReal.ofReal (1/(π*h)) =
          ENNReal.ofReal D⁻¹ * ENNReal.ofReal (1/(π*(h/D))) := by
        rw [←ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      rw [←mul_one (ENNReal.ofReal D⁻¹ * _),←hm,
        ←lintegral_const_mul' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ex_lt _)).ne]
      refine lintegral_congr fun z => ?_
      simp only [ShiftTest.gauss,Polar.density,mul_assoc,←ex_add]
      rw [mesh_square (D := D) hh rfl,ex_add,hc]
      ac_rfl
    _ ≤ _ := by
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_))
        (ex_mono (neg_le_neg ?_))
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity))

end CountingBounds.Paper
end

/-!
# Schur's test for a symmetric mesh step

A Gaussian row bound also controls the columns by symmetry. Translation
then gives the same estimate for every fixed command.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Hidden ShiftTest
open scoped ENNReal

variable {h : ℝ} {f : ℂ → ℝ≥0∞}

private def K (h : ℝ) (x z : ℂ) :=
  ShiftTest.gauss h (z-x) * ex (-(h / 2 * (‖x‖ ^ 2 + ‖z‖ ^ 2)))

private theorem K_symm (h : ℝ) (x z : ℂ) : K h x z = K h z x := by
  simp only [K, ShiftTest.gauss, Polar.density]
  rw [norm_sub_rev z x, add_comm (‖x‖ ^ 2)]

private theorem K_meas (h : ℝ) (x : ℂ) : Measurable (K h x) := by
  unfold K
  fun_prop

private theorem cauchy (μ : Measure ℂ) {u v : ℂ → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) :
    (∫⁻ z, u z * v z ∂μ)^2 ≤ (∫⁻ z, u z ^ 2 ∂μ) * ∫⁻ z, v z ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hu.aemeasurable hv.aemeasurable
  have hs (x : ℝ≥0∞) : (x ^ (1 / (2 : ℝ))) ^ 2 = x := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero : (2:ℝ) ≠ 0),
      ENNReal.rpow_one]
  have hh := pow_le_pow_left₀ bot_le h 2
  rw [mul_pow, hs, hs] at hh
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using hh

private theorem row_sq (h : ℝ) (hf : Measurable f) (x : ℂ) :
    (∫⁻ z, K h x z * f z)^2 ≤ (∫⁻ z, K h x z * ex (-‖z‖^2)) *
      ∫⁻ z, K h x z * (ex (‖z‖^2) * f z ^ 2) := by
  let u := fun z : ℂ => ex (-(‖z‖^2/2))
  let v := fun z : ℂ => ex (‖z‖^2/2) * f z
  have hu : Measurable u := by unfold u; fun_prop
  have hv : Measurable v := by unfold v; fun_prop
  have h₁ (z : ℂ) : u z * v z = f z := by
    dsimp only [u, v]
    rw [← mul_assoc, ← ex_add, neg_add_cancel, ex_zero, one_mul]
  have h₂ (z : ℂ) : u z ^ 2 = ex (-‖z‖^2) := by
    dsimp only [u]
    rw [sq, ← ex_add, ← neg_add, add_halves]
  have h₃ (z : ℂ) : v z ^ 2 = ex (‖z‖^2) * f z ^ 2 := by
    dsimp only [v]
    rw [mul_pow, sq (ex _), ← ex_add, add_halves]
  have hi := cauchy (volume.withDensity (K h x)) hu hv
  simp_rw [h₁, h₂, h₃] at hi
  rw [lintegral_withDensity_eq_lintegral_mul _ (K_meas h x) hf,
    lintegral_withDensity_eq_lintegral_mul _ (K_meas h x)
      (show Measurable (fun z : ℂ => ex (-‖z‖^2)) by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (K_meas h x)
      (show Measurable (fun z : ℂ => ex (‖z‖^2) * f z ^ 2) by fun_prop)] at hi
  exact hi

private theorem kernel_sq {a : ℝ≥0∞}
    (hg : ∀ x, (∫⁻ z, K h x z * ex (-‖z‖^2)) ≤ a * ex (-‖x‖^2))
    (hf : Measurable f) :
    (∫⁻ x, (∫⁻ z, K h x z * f z)^2) ≤ a^2 * ∫⁻ z, f z ^ 2 := by
  let F := fun z : ℂ => ex (‖z‖^2) * f z ^ 2
  have hF : Measurable F := by unfold F; fun_prop
  have hm : Measurable (fun p : ℂ × ℂ =>
      K h p.2 p.1 * ex (-‖p.1‖^2) * (a * F p.2)) := by
    unfold K
    fun_prop
  calc
    _ ≤ ∫⁻ x, ∫⁻ z, K h z x * ex (-‖x‖^2) * (a * F z) := by
      refine lintegral_mono fun x => (row_sq h hf x).trans
        ((mul_le_mul' (hg x) le_rfl).trans_eq ?_)
      rw [← lintegral_const_mul _ (show Measurable
        (fun z => K h x z * (ex (‖z‖^2) * f z ^ 2)) from (K_meas h x).mul hF)]
      refine lintegral_congr fun z => ?_
      rw [K_symm h x z]
      dsimp only [F]
      ac_rfl
    _ ≤ _ := by
      rw [lintegral_lintegral_swap
        (f := fun x z => K h z x * ex (-‖x‖^2) * (a * F z)) hm.aemeasurable,
        ← lintegral_const_mul _ (hf.pow_const (2:ℕ))]
      refine lintegral_mono fun z => ?_
      rw [lintegral_mul_const _ (show Measurable
        (fun x => K h z x * ex (-‖x‖^2)) from (K_meas h z).mul (by fun_prop))]
      refine (mul_le_mul' (hg z) le_rfl).trans_eq ?_
      dsimp only [F]
      rw [mul_mul_mul_comm, ← mul_assoc (ex _), ← ex_add, neg_add_cancel,
        ex_zero, one_mul, sq a]

private theorem mesh_repr (h : ℝ) (hf : Measurable f) (c x : ℂ) :
    meshStep h c f (x+c) =
      ENNReal.ofReal (1+h) * ∫⁻ z, K h x z * f (z+c) := by
  rw [meshStep, circ_density, lintegral_withDensity_eq_lintegral_mul _
    (gauss_meas _) (by fun_prop), ← lintegral_add_left_eq_self
      (fun z => K h x z * f (z+c)) x]
  congr 1
  refine lintegral_congr fun d => ?_
  rw [Pi.mul_apply, K, add_sub_cancel_left, add_right_comm x c d,
    add_sub_cancel_right, add_sub_cancel_right, mul_assoc]

theorem Test.mesh_step {φ : ℂ → ℝ≥0∞} (hφ : Test φ) {h : ℝ} (hh : 0 < h)
    (hg : ∀ x : ℂ, (∫⁻ z : ℂ, (ShiftTest.gauss h (z-x) *
      ex (-(h / 2 * (‖x‖ ^ 2 + ‖z‖ ^ 2)))) * ex (-‖z‖ ^ 2)) ≤
        ENNReal.ofReal ((1+h)⁻¹) * ex (-‖x‖ ^ 2)) (c : ℂ) :
    Test (meshStep h c φ) := by
  have : IsProbabilityMeasure (heat h) := by
    rw [← Drivers.gaussian_product hh]
    infer_instance
  have : IsProbabilityMeasure (circ h) :=
    (Measure.isProbabilityMeasure_map_iff Polar.pack_meas.aemeasurable).mpr inferInstance
  have hm := hφ.1
  obtain ⟨C, hC, hb⟩ := hφ.2.1
  refine ⟨?_, ⟨ENNReal.ofReal (1+h) * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, ?_⟩, ?_⟩
  · unfold meshStep
    apply measurable_const.mul
    apply Measurable.lintegral_prod_right
      (f := fun x d : ℂ => ex (-(h / 2 * (‖x-c‖^2 + ‖x+d-c‖^2))) * φ (x+d))
    fun_prop
  · intro x
    unfold meshStep
    apply mul_le_mul' le_rfl
    refine le_trans (b := ∫⁻ _ : ℂ, C ∂circ h) (lintegral_mono fun d => ?_) (by simp)
    exact (mul_le_of_le_one_left' ((ex_mono (neg_nonpos.mpr (by positivity))).trans_eq
      ex_zero)).trans (hb _)
  · have hi := kernel_sq (h := h) (a := ENNReal.ofReal ((1+h)⁻¹)) hg
      (show Measurable (fun z : ℂ => φ (z+c)) from hm.comp (measurable_id.add measurable_const))
    rw [lintegral_add_right_eq_self (fun z => φ z ^ 2) c] at hi
    rw [← lintegral_add_right_eq_self (fun x => meshStep h c φ x ^ 2) c]
    simp_rw [mesh_repr h hm, mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine (mul_le_mul' le_rfl hi).trans ?_
    rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_pow, one_mul]
    exact hφ.2.2

end CountingBounds.Paper
end

/-!
# Passing the symmetric mesh bound to continuous time
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory Filter Hidden
open scoped ENNReal Topology

theorem mesh_limit {s t : ℝ} (hst : s < t) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : Ω → ℝ≥0∞} (hL : Measurable L)
    {F : ℕ → Ω → ℝ} {C : Ω → ℝ} (hm : ∀ n, Measurable (F n))
    (he : ∀ ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, F n ω ≤ C ω + ε)
    {A : ℝ≥0∞} (h : ∀ n : ℕ, ENNReal.ofReal (1 + meshWidth s t n) ^ (n+1) *
      (∫⁻ ω, L ω * ex (-(F n ω)) ∂μ) ≤ A) :
    (∫⁻ ω, L ω * ex (-C ω) ∂μ) ≤ ex (s-t) * A := by
  let K := fun n => ENNReal.ofReal (1 + meshWidth s t n) ^ (n+1)
  have hK : Tendsto K atTop (𝓝 (ex (t-s))) := by
    refine (ENNReal.tendsto_ofReal ((Real.tendsto_one_add_div_pow_exp (t-s)).comp
      (tendsto_add_atTop_nat 1))).congr' ?_
    filter_upwards with n
    have hn : 0 ≤ 1 + meshWidth s t n := add_nonneg zero_le_one
      (div_nonneg (sub_nonneg.mpr hst.le) (by positivity))
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    exact ENNReal.ofReal_pow hn (n+1)
  let Y := fun n ω => K n * (L ω * ex (-(F n ω)))
  have hm' (n : ℕ) : Measurable (fun ω => L ω * ex (-(F n ω))) :=
    hL.mul (measurable_ex.comp (hm n).neg)
  have hY (n : ℕ) : Measurable (Y n) := measurable_const.mul (hm' n)
  have hA : ex (t-s) * (∫⁻ ω, L ω * ex (-C ω) ∂μ) ≤ A := by
    refine (lintegral_const_mul_le _ _).trans ((lintegral_mono ?_).trans
      ((lintegral_liminf_le (μ := μ) (u := atTop) hY).trans ?_))
    · intro ω
      -- Clipping is only used pointwise, so C need not be measurable.
      have hc : Tendsto (fun n => max (F n ω) (C ω)) atTop (𝓝 (C ω)) := by
        refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
          ha.trans_le (le_max_right _ _), fun b hb => ?_⟩
        obtain ⟨d, hd, hd'⟩ := exists_between hb
        filter_upwards [he ω (d - C ω) (sub_pos.mpr hd)] with n hn
        rw [add_sub_cancel] at hn
        exact max_lt (hn.trans_lt hd') hb
      have hl := ENNReal.Tendsto.const_mul (a := L ω)
        ((continuous_ex.tendsto _).comp hc.neg) (Or.inl (ex_pos _).ne')
      have ht := ENNReal.Tendsto.mul hK (Or.inl (ex_pos _).ne') hl (Or.inr (ex_lt _).ne)
      refine ht.liminf_eq.ge.trans (liminf_le_liminf ?_)
      filter_upwards with n
      exact mul_le_mul_right (mul_le_mul_right
        (ex_mono (neg_le_neg (le_max_left _ _))) _) _
    · refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards with n
      dsimp only [Y]
      rw [lintegral_const_mul _ (hm' n)]
      exact h n
  have hb := mul_le_mul_right hA (ex (s-t))
  rwa [← mul_assoc, ← ex_add, sub_add_sub_cancel, sub_self, ex_zero, one_mul] at hb

end CountingBounds.Paper
end
