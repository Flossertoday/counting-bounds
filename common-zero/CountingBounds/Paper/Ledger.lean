module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.Tactic.Linarith
public import CountingBounds.Paper.Clock
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrating an antitone weight against a derivative

The second mean value theorem applied to the excess over the terminal weight
retains both boundary terms, even when the weight has downward jumps.
-/

namespace CountingBounds.Paper
open MeasureTheory Set

theorem antitone_ledger {a t : ℝ} {h p q : ℝ → ℝ} (hat : a ≤ t)
    (hh : AntitoneOn h (Icc a t)) (hp : ∀ s ∈ Icc a t, 0 ≤ p s)
    (hq : ContinuousOn q (Icc a t)) (hd : ∀ s ∈ Icc a t, HasDerivAt p (q s) s) :
    IntegrableOn (fun s => h s * q s) (Ioc a t) ∧
      h t * p t - h a * p a ≤ ∫ s in Ioc a t, h s * q s := by
  have hh' : AntitoneOn h (uIcc a t) := by rwa [uIcc_of_le hat]
  have hq' : ContinuousOn q (uIcc a t) := by rwa [uIcc_of_le hat]
  have hi : IntervalIntegrable (fun s => h s * q s) volume a t :=
    hh'.intervalIntegrable.mul_continuousOn hq'
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hi,?_⟩
  rw [←intervalIntegral.integral_of_le hat]
  have prim (b : ℝ) (hb : b ∈ Icc a t) : (∫ s in a..b, q s) = p b - p a := by
    have hsub : uIcc a b ⊆ Icc a t := by
      rw [uIcc_of_le hb.1]
      exact Icc_subset_Icc le_rfl hb.2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hd s (hsub hs)) (hq.mono hsub).intervalIntegrable
  have hm : AntitoneOn (fun s => h s - h t) (Icc a t) :=
    fun _ hx _ hy hxy => sub_le_sub (hh hx hy hxy) le_rfl
  have hqi : IntervalIntegrable q volume a t := hq'.intervalIntegrable
  obtain ⟨b,hb,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    (f := fun s => h s - h t) hat (sub_nonneg.mpr le_rfl) hm hqi
  simp_rw [sub_mul] at he
  rw [intervalIntegral.integral_sub hi (hqi.const_mul _),intervalIntegral.integral_const_mul,
    prim t ⟨hat,le_rfl⟩,prim b hb] at he
  have hn := mul_nonneg (sub_nonneg.mpr (hh ⟨le_rfl,hat⟩ ⟨hat,le_rfl⟩ hat)) (hp b hb)
  linarith

end CountingBounds.Paper

/-!
# The integral bound for one history (11)

On every interval starting at positive scale, the antitone quantity is
`exp t * H t`. The smooth multiplier contains both the inverse exponential
and the changing scale. At a point start the elapsed cost is integrable
and the initial potential is squeezed by the scale itself.
-/

namespace CountingBounds.Paper

open MeasureTheory Set
open scoped ENNReal

/-- Pass a two-sided integral estimate to the initial time. Only the continuous
upper bound `r` on the intermediate initial values is needed at that endpoint. -/
private theorem ledger_boundary {a T z : ℝ} {X Y r : ℝ → ℝ} (haT : a < T)
    (hx : IntegrableOn X (Ioc a T)) (hy : IntegrableOn Y (Ioc a T))
    (hr : Continuous r) (h : ∀ s ∈ Ioc a T,
      z + (∫ t in Ioc s T, X t) ≤ r s + ∫ t in Ioc s T, Y t) :
    z + (∫ t in Ioc a T, X t) ≤ r a + ∫ t in Ioc a T, Y t := by
  have cont {Z : ℝ → ℝ} (hz : IntegrableOn Z (Ioc a T)) :
      ContinuousOn (fun s => ∫ t in s..T, Z t) (closure (Ioc a T)) := by
    rw [closure_Ioc haT.ne, ← uIcc_of_le haT.le]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le haT.le]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hz
  have hmem : a ∈ closure (Ioc a T) := by
    rw [closure_Ioc haT.ne]
    exact ⟨le_rfl, haT.le⟩
  rw [← intervalIntegral.integral_of_le haT.le, ← intervalIntegral.integral_of_le haT.le]
  refine le_on_closure (f := fun s => z + ∫ t in s..T, X t)
    (g := fun s => r s + ∫ t in s..T, Y t) ?_ (continuousOn_const.add (cont hx))
    (hr.continuousOn.add (cont hy)) hmem
  intro s hs
  simp only [intervalIntegral.integral_of_le hs.2]
  exact h s hs

private theorem ledger_ofReal {a T c : ℝ} {X : ℝ → ℝ} {x : ℝ → ℝ≥0∞}
    (hc : 0 ≤ c) (hi : IntegrableOn X (Ioc a T)) (hn : ∀ u ∈ Ioc a T, 0 ≤ X u)
    (he : ∀ u ∈ Ioc a T, ENNReal.ofReal (X u) = x u) :
    ENNReal.ofReal (c + ∫ u in Ioc a T, X u) =
      ENNReal.ofReal c + ∫⁻ u in Ioc a T, x u := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a T)] X := ae_restrict_of_forall_mem measurableSet_Ioc hn
  rw [ENNReal.ofReal_add hc (integral_nonneg_of_ae hnn),
    ofReal_integral_eq_lintegral_ofReal hi hnn]
  exact congrArg (_ + ·) (lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc he))

private theorem ledger_cancel (t x y : ℝ) :
    Real.exp t * x * (Real.exp (-t) * y) = y * x := by
  rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm]

/-- The derivative of the price and the term from a possible click
combine to give exactly the nonnegative error coefficient. -/
private theorem ledger_cost {i t m l h b α δ : ℝ}
    (ht : 0 ≤ t) (hl : 0 ≤ l) (hδ : 0 ≤ δ) (hcap : Real.sqrt (v i t) * h ≤ m)
    (hstep : b + α * v i t ^ 2 * m ≤
      v i t * (v i t * Real.sqrt (v i t) * h) + δ * v i t * l) :
    Real.exp t * h * priceSlope i t + (b + α * v i t ^ 2 * m) ≤
      δ * l + err i t * m := by
  calc
    _ ≤ Real.exp t * h * priceSlope i t +
        (v i t * (v i t * Real.sqrt (v i t) * h) + δ * v i t * l) :=
      add_le_add le_rfl hstep
    _ = δ * v i t * l + err i t * (Real.sqrt (v i t) * h) := by
      unfold priceSlope err
      rw [mul_assoc (Real.exp (-t)), ledger_cancel]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hδ (v_le_one i t)) hl)
      (mul_le_mul_of_nonneg_left hcap (err_nonneg i ht))

/-- Integrate on all intervals with a regular left endpoint. In particular
the argument allows jumps of the antitone factor anywhere after that time. -/
private theorem ledger_positive {s T : ℝ} {X Y h p q : ℝ → ℝ} (hsT : s ≤ T)
    (hx : IntegrableOn X (Ioc s T)) (hy : IntegrableOn Y (Ioc s T))
    (hh : AntitoneOn h (Icc s T)) (hp : ∀ u ∈ Icc s T, 0 ≤ p u)
    (hq : ContinuousOn q (Icc s T)) (hd : ∀ u ∈ Icc s T, HasDerivAt p (q u) u)
    (hcost : ∀ u ∈ Ioc s T, h u * q u + X u ≤ Y u) :
    h T * p T + (∫ t in Ioc s T, X t) ≤ h s * p s + ∫ t in Ioc s T, Y t := by
  obtain ⟨hi, hb⟩ := antitone_ledger hsT hh hp hq hd
  have hc := setIntegral_mono_on (hi.add hx) hy measurableSet_Ioc hcost
  simp only [Pi.add_apply, integral_add hi hx] at hc
  linarith

private theorem ledger_real {i a T : ℝ} {H X Y : ℝ → ℝ}
    (ha : 0 ≤ a) (haT : a ≤ T) (hx : IntegrableOn X (Ioc a T)) (hy : IntegrableOn Y (Ioc a T))
    (hcost : ∀ t ∈ Ioc a T, Real.exp t * H t * priceSlope i t + X t ≤ Y t)
    (hanti : ∀ s ∈ Icc a T, 0 < v i s →
      AntitoneOn (fun t => Real.exp t * H t) (Icc s T))
    (hzero : a = 0 → i = 0 → ∀ t ∈ Ioc a T, Real.sqrt (v i t) * H t ≤ 1) :
    v i T * Real.sqrt (v i T) * H T + (∫ t in Ioc a T, X t) ≤
      v i a * Real.sqrt (v i a) * H a + ∫ t in Ioc a T, Y t := by
  have pos (s : ℝ) (hs : s ∈ Icc a T) (hv : 0 < v i s) :
      v i T * Real.sqrt (v i T) * H T + (∫ t in Ioc s T, X t) ≤
        v i s * Real.sqrt (v i s) * H s + ∫ t in Ioc s T, Y t := by
    have hsub : Ioc s T ⊆ Ioc a T := Ioc_subset_Ioc_left hs.1
    have hd (t : ℝ) (ht : t ∈ Icc s T) :
        HasDerivAt (priceFactor i) (priceSlope i t) t := by
      apply hasDerivAt_priceFactor
      rcases ht.1.eq_or_lt with rfl | hst
      · exact hv
      · have h := (ha.trans hs.1).trans_lt hst
        exact v_pos h.le (.inl h)
    have h := ledger_positive hs.2 (hx.mono_set hsub) (hy.mono_set hsub)
      (hanti s hs hv) (fun t _ => priceFactor_nonneg i t)
      (continuous_priceSlope i).continuousOn hd (fun t ht => hcost t (hsub ht))
    simpa only [priceFactor, ledger_cancel] using h
  rcases haT.eq_or_lt with rfl | hat
  · simp
  by_cases h : 0 < a ∨ i ≠ 0
  · exact pos a ⟨le_rfl, haT⟩ (v_pos ha h)
  have ha0 := ha.eq_or_lt.resolve_right (fun h' => h (.inl h'))
  have hi := not_not.mp (fun h' : i ≠ 0 => h (.inr h'))
  have hv : v i a = 0 := by simp [v, hi, ← ha0]
  have eq : v i a * Real.sqrt (v i a) * H a = v i a := by rw [hv, zero_mul, zero_mul]
  rw [eq]
  refine ledger_boundary hat hx hy (continuous_v i) ?_
  intro s hs
  have hpos := ha.trans_lt hs.1
  refine (pos s ⟨hs.1.le, hs.2⟩ (v_pos hpos.le (.inl hpos))).trans (add_le_add ?_ le_rfl)
  rw [mul_assoc]
  exact mul_le_of_le_one_right (v_nonneg i hpos.le) (hzero ha0.symm hi s hs)

/-- Equation (11), retaining the terminal potential. The click term `B`
already includes the factor `v ^ (3/2)`. The mass bound `hzero` is needed
only for the empty history at a point start. -/
theorem record_ledger {i a T α δ : ℝ} {M L H B : ℝ → ℝ}
    (ha : 0 ≤ a) (haT : a ≤ T) (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hm : IntegrableOn M (Ioc a T)) (hl : IntegrableOn L (Ioc a T))
    (hb : IntegrableOn B (Ioc a T))
    (hM : ∀ u ∈ Ioc a T, 0 ≤ M u) (hL : ∀ u ∈ Ioc a T, 0 ≤ L u)
    (hB : ∀ u ∈ Ioc a T, 0 ≤ B u) (hH : ∀ u ∈ Icc a T, 0 ≤ H u)
    (hcap : ∀ u ∈ Icc a T, Real.sqrt (v i u) * H u ≤ M u)
    (hstep : ∀ u ∈ Ioc a T, B u + α * v i u ^ 2 * M u ≤
      v i u * (v i u * Real.sqrt (v i u) * H u) + δ * v i u * L u)
    (hanti : ∀ s ∈ Icc a T, 0 < v i s →
      AntitoneOn (fun t => Real.exp t * H t) (Icc s T))
    (hzero : a = 0 → i = 0 → ∀ u ∈ Ioc a T, M u ≤ 1) :
    ENNReal.ofReal (v i T * Real.sqrt (v i T) * H T) +
      (∫⁻ u in Ioc a T, ENNReal.ofReal (B u) +
        ENNReal.ofReal (α * v i u ^ 2) * ENNReal.ofReal (M u)) ≤
    ENNReal.ofReal (v i a * Real.sqrt (v i a) * H a) +
      ∫⁻ u in Ioc a T, ENNReal.ofReal δ * ENNReal.ofReal (L u) +
        ENNReal.ofReal (err i u) * ENNReal.ofReal (M u) := by
  let X := fun u => B u + α * v i u ^ 2 * M u
  let Y := fun u => δ * L u + err i u * M u
  have im {f : ℝ → ℝ} (hf : Continuous f) :
      IntegrableOn (fun u => f u * M u) (Ioc a T) :=
    IntegrableOn.continuousOn_mul_of_subset hf.continuousOn hm
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hx : IntegrableOn X (Ioc a T) :=
    hb.add (im (f := fun u => α * v i u ^ 2) (continuous_const.mul ((continuous_v i).pow 2)))
  have hy : IntegrableOn Y (Ioc a T) := (hl.const_mul δ).add (im (continuous_err i))
  have hF (u : ℝ) (hu : u ∈ Icc a T) : 0 ≤ v i u * Real.sqrt (v i u) * H u :=
    mul_nonneg (mul_nonneg (v_nonneg i (ha.trans hu.1)) (Real.sqrt_nonneg _)) (hH u hu)
  have hv (u : ℝ) : 0 ≤ α * v i u ^ 2 := mul_nonneg hα (sq_nonneg _)
  have he (u : ℝ) (hu : u ∈ Ioc a T) : 0 ≤ err i u := err_nonneg i (ha.trans hu.1.le)
  have hxn (u : ℝ) (hu : u ∈ Ioc a T) : 0 ≤ X u :=
    add_nonneg (hB u hu) (mul_nonneg (hv u) (hM u hu))
  have hyn (u : ℝ) (hu : u ∈ Ioc a T) : 0 ≤ Y u :=
    add_nonneg (mul_nonneg hδ (hL u hu)) (mul_nonneg (he u hu) (hM u hu))
  rw [← ledger_ofReal (hF T ⟨haT, le_rfl⟩) hx hxn,
    ← ledger_ofReal (hF a ⟨le_rfl, haT⟩) hy hyn]
  · refine ENNReal.ofReal_le_ofReal (ledger_real ha haT hx hy ?_ hanti ?_)
    · exact fun t ht => ledger_cost (ha.trans ht.1.le) (hL t ht) hδ
        (hcap t (Ioc_subset_Icc_self ht)) (hstep t ht)
    · exact fun ha0 hi t ht => (hcap t (Ioc_subset_Icc_self ht)).trans (hzero ha0 hi t ht)
  · intro u hu
    unfold Y
    rw [ENNReal.ofReal_add (mul_nonneg hδ (hL u hu)) (mul_nonneg (he u hu) (hM u hu)),
      ENNReal.ofReal_mul hδ, ENNReal.ofReal_mul (he u hu)]
  · intro u hu
    unfold X
    rw [ENNReal.ofReal_add (hB u hu) (mul_nonneg (hv u) (hM u hu)), ENNReal.ofReal_mul (hv u)]

end CountingBounds.Paper
