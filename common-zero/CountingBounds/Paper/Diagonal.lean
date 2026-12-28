module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import CountingBounds.Paper.Projection

@[expose] public section

/-!
# Recovering the diagonal from positive tests of linear growth

Finite sums give a lower bound for every positive test. Abel continuity at one
rules out lost mass for the weight `j + 1`. Comparing a signed test with both
signs of its linear majorant then gives exact summation.
-/

noncomputable section
namespace CountingBounds.Paper
open Filter Finset
open scoped Topology

namespace DiagonalSeries

private def wt (j : ℕ) : ℝ := (j : ℝ) + 1
private def atom (k j : ℕ) : ℝ := if k = j then 1 else 0
private def cut (f : ℕ → ℝ) (s : Finset ℕ) (j : ℕ) : ℝ := if j ∈ s then f j else 0

private theorem wt_nonneg (j : ℕ) : 0 ≤ wt j := by unfold wt; positivity

variable {L : (ℕ → ℝ) →ₗ[ℝ] ℝ}

private def Pos (L : (ℕ → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → (∃ C : ℝ, ∀ j, |f j| ≤ C * wt j) → 0 ≤ L f

private theorem positive (hp : Pos L) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ j, 0 ≤ f j) (hb : ∀ j, f j ≤ C * wt j) : 0 ≤ L f :=
  hp f hf ⟨C, fun j => by rw [abs_of_nonneg (hf j)]; exact hb j⟩

private theorem atom_nonneg (hp : Pos L) (k : ℕ) : 0 ≤ L (atom k) := by
  refine positive hp (C := 1) (fun j => by unfold atom; split <;> simp) ?_
  intro j
  unfold atom wt
  split
  · simp
  · positivity

private theorem cut_apply (L : (ℕ → ℝ) →ₗ[ℝ] ℝ) (f : ℕ → ℝ) (s : Finset ℕ) :
    L (cut f s) = ∑ j ∈ s, f j * L (atom j) := by
  have h : cut f s = ∑ j ∈ s, f j • atom j := by
    funext i
    simp [cut, atom]
  rw [h, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem bounded_sum (hp : Pos L) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ j, 0 ≤ f j) (hb : ∀ j, f j ≤ C * wt j) :
    ∃ x : ℝ, HasSum (fun j => f j * L (atom j)) x ∧ x ≤ L f := by
  have ht (s : Finset ℕ) : (∑ j ∈ s, f j * L (atom j)) ≤ L f := by
    rw [← cut_apply, ← sub_nonneg, ← map_sub]
    refine positive hp (C := C) ?_ ?_
    · intro j
      simp only [Pi.sub_apply, cut]
      split <;> simp [hf j]
    · intro j
      simp only [Pi.sub_apply, cut]
      split
      · rw [sub_self]
        exact (hf j).trans (hb j)
      · rw [sub_zero]
        exact hb j
  have hs := summable_of_sum_le (fun j => mul_nonneg (hf j) (atom_nonneg hp j)) ht
  exact ⟨_, hs.hasSum, hs.tsum_le_of_sum_le ht⟩

private theorem damped_le (hp : Pos L) {x s : ℝ} (hx : HasSum (fun j => wt j * L (atom j)) x)
    (hs : 0 ≤ s) (hs' : s < 1) :
    L (fun j => wt j * s ^ j) ≤ x := by
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hs hs').mul_const (L wt)
  have ht := hx.tendsto_sum_nat.add hz
  rw [zero_mul, add_zero] at ht
  refine ge_of_tendsto' ht fun n => ?_
  change L (fun j => wt j * s ^ j) ≤ (∑ j ∈ range n, wt j * L (atom j)) + s ^ n * L wt
  rw [← cut_apply, ← smul_eq_mul, ← map_smul, ← map_add, ← sub_nonneg, ← map_sub]
  refine positive hp (C := 2) ?_ ?_
  · intro j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cut, mem_range]
    rw [sub_nonneg, mul_comm (s ^ n)]
    split
    · exact le_add_of_le_of_nonneg
        (mul_le_of_le_one_right (wt_nonneg j) (pow_le_one₀ hs hs'.le))
        (mul_nonneg (wt_nonneg j) (pow_nonneg hs n))
    · rename_i hj
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hs hs'.le (le_of_not_gt hj)) (wt_nonneg j)
  · intro j
    have h := mul_le_of_le_one_left (wt_nonneg j) (pow_le_one₀ hs hs'.le (n := n))
    have h0 := mul_nonneg (wt_nonneg j) (pow_nonneg hs j)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cut]
    split <;> linarith only [h, h0, wt_nonneg j]

private theorem full_weight (hp : Pos L)
    (hlim : Tendsto (fun s : ℝ => L (fun j => wt j * s ^ j)) (𝓝[<] 1) (𝓝 (L wt))) :
    HasSum (fun j => wt j * L (atom j)) (L wt) := by
  obtain ⟨x, hx, hle⟩ := bounded_sum hp (C := 1) wt_nonneg (fun j => by rw [one_mul])
  have hge : L wt ≤ x := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs hs0
    exact damped_le hp hx (le_of_lt hs0) hs
  exact (le_antisymm hle hge) ▸ hx

private theorem signed_sum (hp : Pos L)
    (hw : HasSum (fun j => wt j * L (atom j)) (L wt))
    (f : ℕ → ℝ) {C : ℝ} (hb : ∀ j, |f j| ≤ C * wt j) :
    HasSum (fun j => f j * L (atom j)) (L f) := by
  have lo (j : ℕ) := (abs_le.mp (hb j)).1
  have hi (j : ℕ) := (abs_le.mp (hb j)).2
  obtain ⟨x, hx, hle⟩ := bounded_sum hp (f := C • wt + f) (C := 2 * C)
    (fun j => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [lo j])
    (fun j => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hi j])
  obtain ⟨y, hy, hle'⟩ := bounded_sum hp (f := C • wt - f) (C := 2 * C)
    (fun j => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hi j])
    (fun j => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [lo j])
  have hf : HasSum (fun j => f j * L (atom j)) (x - C * L wt) := by
    refine (hx.sub (hw.mul_left C)).congr_fun fun j => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hy' : y = C * L wt - (x - C * L wt) := by
    refine hy.unique (((hw.mul_left C).sub hf).congr_fun fun j => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [map_add, map_smul, smul_eq_mul] at hle
  rw [map_sub, map_smul, smul_eq_mul] at hle'
  rwa [show L f = x - C * L wt by linarith]

end DiagonalSeries

open DiagonalSeries in
theorem diagonal_sum {L : (ℕ → ℝ) →ₗ[ℝ] ℝ}
    (hp : ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) → (∃ C : ℝ, ∀ j, |f j| ≤ C * ((j : ℝ) + 1)) →
      0 ≤ L f)
    (hlim : Tendsto (fun s : ℝ => L (fun j : ℕ => ((j : ℝ) + 1) * s ^ j))
      (𝓝[<] 1) (𝓝 (L (fun j : ℕ => (j : ℝ) + 1)))) :
    ∃ p : ℕ → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ f : ℕ → ℝ,
      (∃ C : ℝ, ∀ j, |f j| ≤ C * ((j : ℝ) + 1)) → HasSum (fun j => f j * p j) (L f) := by
  refine ⟨fun j => L (atom j), atom_nonneg hp, fun f h => ?_⟩
  obtain ⟨C, hC⟩ := h
  exact signed_sum hp (full_weight hp hlim) f hC

end CountingBounds.Paper
end

/-!
# Continuity at full scale of the radial energy tests

For scales between one half and one, four times the original weighted energy
is an integrable majorant. No higher moment is required at the limiting scale.
-/

noncomputable section
namespace CountingBounds.Paper
open Filter MeasureTheory PairTest
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {x : Ω → ℂ}

private theorem diagonal_majorant {s a u : ℝ} (hs : 1 / 2 < s) (hs1 : s < 1)
    (ha : 0 ≤ a) (hu : 0 ≤ u) :
    ‖a * (1 / s ^ 2 * u * Real.exp (-(1 / s - 1) * u))‖ ≤ 4 * (a * u) := by
  have hs0 : 0 < s := by linarith
  have hinv : 1 / s ^ 2 ≤ 4 := by
    apply (div_le_iff₀ (by positivity : 0 < s ^ 2)).mpr
    linarith only [pow_le_pow_left₀ (by norm_num) hs.le 2]
  have hexp : Real.exp (-(1 / s - 1) * u) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply mul_nonpos_of_nonpos_of_nonneg _ hu
    apply neg_nonpos.mpr
    exact sub_nonneg.mpr ((le_div_iff₀ hs0).mpr (by simpa using hs1.le))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity) hexp).trans
    (mul_le_mul_of_nonneg_right hinv hu)) ha

theorem diagonal_energy_limit (h : Sample μ w x) :
    Tendsto (fun s : ℝ => ∫ ω, w ω * (1 / s ^ 2 * size (x ω) *
        Real.exp (-(1 / s - 1) * size (x ω))) ∂μ)
      (𝓝[<] 1) (𝓝 (energy μ w x)) := by
  unfold energy
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => 4 * (w ω * size (x ω)))
    ?_ ?_ ((h.test_int small_size).const_mul 4) ?_
  · refine Eventually.of_forall fun s => Measurable.aestronglyMeasurable ?_
    have hw := h.weight
    have hx := h.coord
    fun_prop
  · filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
    exact ae_of_all _ fun ω => diagonal_majorant hs.1 hs.2 (h.pos ω) (size_pos _)
  · refine ae_of_all _ fun ω => ?_
    have hc : ContinuousAt (fun s : ℝ => w ω * (1 / s ^ 2 * size (x ω) *
        Real.exp (-(1 / s - 1) * size (x ω)))) 1 := by
      fun_prop (disch := norm_num)
    simpa using hc.continuousWithinAt (s := Set.Iio (1 : ℝ)) |>.tendsto

end CountingBounds.Paper
end

/-!
# Radial tests for the diagonal sequence

For `0 < s ≤ 1` the exponential in the radial test is bounded by one.
The polynomial identity itself only requires positive variance.
-/

noncomputable section
namespace CountingBounds.Paper
open Real MeasureTheory PairTest

theorem diagonal_small {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    small (fun z => 1 / s ^ 2 * size z * exp (-(1 / s - 1) * size z)) := by
  refine ⟨by fun_prop, 1 / s ^ 2, fun z => ?_⟩
  have hz := size_pos z
  have ht : 0 ≤ 1 / s - 1 := sub_nonneg.mpr ((one_le_div hs).mpr hs1)
  have he : exp (-(1 / s - 1) * size z) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hz)
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) he).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

theorem diagonal_poly {s : ℝ} (hs : 0 < s) (_hs1 : s ≤ 1) (P : Polynomial ℂ) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * s ^ j * coeffEnergy P.coeff j)
      (∫ z, poly P z * (1 / s ^ 2 * size z * exp (-(1 / s - 1) * size z)) ∂law) := by
  have h := (poly_modes P hs 1).mul_left (1 / s)
  rw [← integral_const_mul] at h
  have he (z : ℂ) : 1 / s * (poly P z * (size z ^ 1 * basisK s (size z))) =
      poly P z * (1 / s ^ 2 * size z * exp (-(1 / s - 1) * size z)) := by
    rw [basisK, pow_one]
    ring
  simp_rw [he] at h
  refine h.congr_fun fun j => ?_
  rw [coeffEnergy, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ s j]
  field_simp

end CountingBounds.Paper
end

/-!
# Positive extension of diagonal tests

On the subspace of sequences dominated by a multiple of `j + 1`, this sequence
is an order unit. It is also a paired test, realized by the squared radius.
Riesz extension therefore preserves positivity on the entire subspace. Outside
it we only use an algebraic extension, with no assertion about its sign.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory PairTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {x : Ω → ℂ}

/-- On the domain of paired tests the value is uniquely determined by order. -/
private theorem extend_paired {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : Tests μ w x) (s : PointedCone ℝ E) (D : E →ₗ[ℝ] (Polynomial ℂ → ℝ))
    (pos : ∀ f ∈ s, ∀ P, 0 ≤ D f P)
    (dense : ∀ g : E, ∃ f a, Paired μ w x (D f) a ∧ f + g ∈ s) :
    ∃ L : E →ₗ[ℝ] ℝ, (∀ f ∈ s, 0 ≤ L f) ∧
      ∀ f a, Paired μ w x (D f) a → L f = a := by
  have hz : Paired μ w x (D 0) 0 := by
    rw [map_zero]
    change Paired μ w x (fun _ => 0) 0
    simpa only [zero_mul] using (Paired.mass h.1).mul 0
  let W : Submodule ℝ E := {
    carrier := {f | ∃ a, Paired μ w x (D f) a}
    zero_mem' := ⟨0, hz⟩
    add_mem' := by
      rintro f g ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [map_add]; exact ha.add hb⟩
    smul_mem' := by
      rintro c f ⟨a, ha⟩
      exact ⟨c * a, by rw [map_smul]; exact ha.mul c⟩ }
  have hw (u : W) : ∃ a, Paired μ w x (D u.val) a := u.property
  choose t ht using hw
  have uniq (u : W) (a : ℝ) (ha : Paired μ w x (D u.val) a) : t u = a :=
    le_antisymm ((ht u).le ha h fun _ => le_rfl) (ha.le (ht u) h fun _ => le_rfl)
  let T : E →ₗ.[ℝ] ℝ := ⟨W, {
    toFun := t
    map_add' := by
      intro u v
      apply uniq
      rw [Submodule.coe_add, map_add]
      exact (ht u).add (ht v)
    map_smul' := by
      intro c u
      apply uniq
      rw [Submodule.coe_smul_of_tower, map_smul]
      exact (ht u).mul c }⟩
  have hpos (u : T.domain) (hu : u.val ∈ s) : 0 ≤ T u := by
    apply hz.le (ht u) h
    intro P
    rw [map_zero]
    exact pos _ hu P
  have hd (g : E) : ∃ u : T.domain, u.val + g ∈ s := by
    obtain ⟨f, a, ha, hg⟩ := dense g
    exact ⟨⟨f, a, ha⟩, hg⟩
  obtain ⟨L, he, hp⟩ := riesz_extension s T hpos hd
  refine ⟨L, hp, fun f a ha => ?_⟩
  let u : W := ⟨f, a, ha⟩
  exact (he u).trans (uniq u a ha)

private def controlled : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ j, |f j| ≤ C * ((j : ℝ) + 1)}
  zero_mem' := ⟨0, fun j => by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨B, hB⟩
    refine ⟨C + B, fun j => ?_⟩
    rw [Pi.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hC j) (hB j))
  smul_mem' := by
    rintro c f ⟨C, hC⟩
    refine ⟨|c| * C, fun j => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC j) (abs_nonneg _)

private def positiveSeq : PointedCone ℝ controlled where
  carrier := {f | ∀ j, 0 ≤ f.val j}
  zero_mem' := fun _ => le_rfl
  add_mem' := fun hf hg j => add_nonneg (hf j) (hg j)
  smul_mem' := fun c _ hf j => mul_nonneg c.property (hf j)

private def diagonalEval : controlled →ₗ[ℝ] (Polynomial ℂ → ℝ) where
  toFun f P := ∑' j, f.val j * coeffEnergy P.coeff j
  map_add' := by
    intro f g
    funext P
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    exact ((polyWeight_hasSum P f.val).summable.tsum_add (polyWeight_hasSum P g.val).summable)
  map_smul' := by
    intro c f
    funext P
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_assoc,
      RingHom.id_apply, tsum_mul_left]

private theorem paired_unit (h : Tests μ w x) :
    ∃ u : controlled, (∀ j : ℕ, u.val j = (j : ℝ) + 1) ∧
      Paired μ w x (diagonalEval u) (∫ ω, w ω * size (x ω) ∂μ) := by
  let u : controlled := ⟨fun j => (j : ℝ) + 1, 1, fun j => by
    rw [one_mul, abs_of_nonneg (by positivity)]⟩
  have he : diagonalEval u = fun P => ∫ z, poly P z * size z ∂law :=
    funext fun P => (poly_rate P).tsum_eq
  exact ⟨u, fun _ => rfl, he.symm ▸ Paired.of_small h.1 small_size⟩

theorem diagonal_extension (h : Tests μ w x) :
    ∃ L : (ℕ → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j) →
        (∃ C : ℝ, ∀ j, |f j| ≤ C * ((j : ℝ) + 1)) → 0 ≤ L f) ∧
      ∀ (f : ℕ → ℝ) (a : ℝ), (∃ C : ℝ, ∀ j, |f j| ≤ C * ((j : ℝ) + 1)) →
        Paired μ w x (fun P => ∑' j, f j * coeffEnergy P.coeff j) a → L f = a := by
  have pos (f : controlled) (hf : f ∈ positiveSeq) (P : Polynomial ℂ) :
      0 ≤ diagonalEval f P :=
    tsum_nonneg fun j => mul_nonneg (hf j) (coeffEnergy_nonneg _ _)
  have dense (g : controlled) :
      ∃ f a, Paired μ w x (diagonalEval f) a ∧ f + g ∈ positiveSeq := by
    obtain ⟨C, hC⟩ := g.property
    obtain ⟨u, hu, hp⟩ := paired_unit h
    refine ⟨C • u, C * (∫ ω, w ω * size (x ω) ∂μ), ?_, ?_⟩
    · rw [map_smul]
      exact hp.mul C
    · intro j
      change 0 ≤ C * u.val j + g.val j
      rw [hu]
      linarith only [(abs_le.mp (hC j)).1]
  obtain ⟨L, hp, he⟩ := extend_paired h positiveSeq diagonalEval pos dense
  obtain ⟨F, hF⟩ := L.exists_extend
  have agree (g : controlled) : F g.val = L g := LinearMap.congr_fun hF g
  exact ⟨F, fun f hf hc => (hp ⟨f, hc⟩ hf).trans_eq (agree ⟨f, hc⟩).symm,
    fun f a hc ha => (agree ⟨f, hc⟩).trans (he ⟨f, hc⟩ a ha)⟩

end CountingBounds.Paper
end

/-!
# A common diagonal sequence for mixed samples

The polynomial moments are diagonal in the monomial basis. Once one sequence
represents all paired tests of linear growth, it also gives the four sums in
(8), at the original scale of the sample.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory PairTest

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {x : Ω → ℂ}

/-- The same nonnegative sequence gives mass, intensity, Gaussian overlap
and the quantity controlling the loss in the two-copy projection. -/
structure Diagonal (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) (p : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ p j
  mass : HasSum p (amount μ w)
  rate : HasSum (fun j : ℕ => ((j : ℝ) + 1) * p j) (energy μ w x)
  peak : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j * p j) (Paper.peak μ w x)
  drop : HasSum (fun j : ℕ => ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j * p j) (deficit μ w x)
  test : ∀ (f : ℕ → ℝ) (a : ℝ), (∃ C : ℝ, ∀ j, |f j| ≤ C * ((j : ℝ) + 1)) →
    Paired μ w x (fun P => ∑' j, f j * coeffEnergy P.coeff j) a → HasSum (fun j => f j * p j) a

theorem diagonal_paired (h : Sample μ w x) {f : ℕ → ℝ} {g : ℂ → ℝ} (hg : small g)
    (hs : ∀ P : Polynomial ℂ, HasSum (fun j => f j * coeffEnergy P.coeff j)
      (∫ z, poly P z * g z ∂law)) :
    Paired μ w x (fun P => ∑' j, f j * coeffEnergy P.coeff j) (∫ ω, w ω * g (x ω) ∂μ) := by
  have he (P : Polynomial ℂ) := (hs P).tsum_eq
  simp_rw [he]
  exact Paired.of_small h hg

theorem diagonal_scale_control {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, ∀ j : ℕ, |((j : ℝ) + 1) * s ^ j| ≤ C * ((j : ℝ) + 1) := by
  refine ⟨1, fun j => ?_⟩
  rw [one_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs hs1)

theorem diagonal_rate_control :
    ∃ C : ℝ, ∀ j : ℕ, |(j : ℝ) + 1| ≤ C * ((j : ℝ) + 1) :=
  ⟨1, fun j => by rw [one_mul, abs_of_nonneg (by positivity)]⟩

theorem diagonal_of_tests {p : ℕ → ℝ} (h : Sample μ w x) (hp : ∀ j, 0 ≤ p j)
    (ht : ∀ (f : ℕ → ℝ) (a : ℝ), (∃ C : ℝ, ∀ j, |f j| ≤ C * ((j : ℝ) + 1)) →
      Paired μ w x (fun P => ∑' j, f j * coeffEnergy P.coeff j) a → HasSum (fun j => f j * p j) a) :
    Diagonal μ w x p := by
  refine ⟨hp, ?_, ?_, ?_, ?_, ht⟩
  · have hc : ∃ C : ℝ, ∀ j : ℕ, |(1 : ℝ)| ≤ C * ((j : ℝ) + 1) :=
      ⟨1, fun j => by rw [abs_one, one_mul]; exact le_add_of_nonneg_left (Nat.cast_nonneg j)⟩
    have hm : Paired μ w x (fun P => ∑' j, 1 * coeffEnergy P.coeff j) (amount μ w) := by
      simp_rw [one_mul, fun P => (poly_mass P).tsum_eq]
      exact Paired.mass h
    simpa only [one_mul] using ht (fun _ => 1) (amount μ w) hc hm
  · exact ht (fun j => (j : ℝ) + 1) (energy μ w x) diagonal_rate_control
      (diagonal_paired h small_size poly_rate)
  · refine ht (fun j => (1 / 2 : ℝ) ^ j) (peak μ w x) ⟨1, fun j => ?_⟩
      (diagonal_paired h small_peak poly_peak)
    rw [one_mul, abs_of_nonneg (by positivity)]
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg j))
  · exact ht (fun j => ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) (deficit μ w x)
      (diagonal_scale_control (by norm_num) (by norm_num))
      (diagonal_paired h small_drop poly_drop)

end CountingBounds.Paper
end

/-!
# The diagonal representation of a sample satisfying the one-copy tests

The damped intensity is a paired polynomial test at every scale in `(0, 1]`.
Its limit is the full intensity. Thus the positive extension is countably
additive on the whole class of sequences of at most linear growth.
-/

noncomputable section
namespace CountingBounds.Paper
open Filter MeasureTheory PairTest
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {x : Ω → ℂ}

theorem diagonal_scale_paired (h : Sample μ w x) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Paired μ w x (fun P => ∑' j : ℕ, ((j : ℝ) + 1) * s ^ j * coeffEnergy P.coeff j)
      (∫ ω, w ω * (1 / s ^ 2 * size (x ω) * Real.exp (-(1 / s - 1) * size (x ω))) ∂μ) :=
  diagonal_paired h (diagonal_small hs hs1) (diagonal_poly hs hs1)

theorem Diagonal.scale {p : ℕ → ℝ} (hp : Diagonal μ w x p) (h : Sample μ w x)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * s ^ j * p j)
      (∫ ω, w ω * (1 / s ^ 2 * size (x ω) * Real.exp (-(1 / s - 1) * size (x ω))) ∂μ) :=
  hp.test (fun j => ((j : ℝ) + 1) * s ^ j) _ (diagonal_scale_control hs.le hs1)
    (diagonal_scale_paired h hs hs1)

/-- Every sample passing the tests has a single nonnegative diagonal that
simultaneously realizes (8) and all paired tests of at most linear growth. -/
theorem diagonal_exists (h : Tests μ w x) : ∃ p, Diagonal μ w x p := by
  obtain ⟨L, hp, he⟩ := diagonal_extension h
  have hrate : L (fun j => (j : ℝ) + 1) = energy μ w x :=
    he _ _ diagonal_rate_control (diagonal_paired h.1 small_size poly_rate)
  have hlim : Tendsto (fun s : ℝ => L (fun j => ((j : ℝ) + 1) * s ^ j))
      (𝓝[<] 1) (𝓝 (L (fun j => (j : ℝ) + 1))) := by
    rw [hrate]
    apply (diagonal_energy_limit h.1).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact (he _ _ (diagonal_scale_control hs.1.le hs.2.le)
      (diagonal_scale_paired h.1 hs.1 hs.2.le)).symm
  obtain ⟨p, hn, ht⟩ := diagonal_sum hp hlim
  refine ⟨p, diagonal_of_tests h.1 hn (fun f a hc ha => ?_)⟩
  rw [← he f a hc ha]
  exact ht f hc

end CountingBounds.Paper
end

/-!
# Uniqueness of the diagonal

Once the first `n` coefficients agree, compare both damped intensities after
division by `s ^ n`. The tail of the second series is at most `s` times
its full intensity, so sending `s` down to zero isolates the next coefficient.
-/

noncomputable section
namespace CountingBounds.Paper
open Filter MeasureTheory PairTest
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} {x : Ω → ℂ}

private theorem diagonal_next_le {p q : ℕ → ℝ} (hp : Diagonal μ w x p) (hq : Diagonal μ w x q)
    (h : Sample μ w x) {n : ℕ} (he : ∀ j < n, p j = q j) : p n ≤ q n := by
  have ht : Tendsto (fun s : ℝ => s * energy μ w x) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.mul_const (energy μ w x)
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 1 by positivity)
  apply sub_nonpos.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  apply le_of_mul_le_mul_left _ (pow_pos hs.1 n)
  rw [← mul_assoc (s ^ n) s, ← pow_succ]
  have hsum := ((hp.scale h hs.1 hs.2.le).sub (hq.scale h hs.1 hs.2.le)).add
    (hq.rate.mul_left (s ^ (n + 1)))
  rw [sub_self, zero_add] at hsum
  refine hasSum_le (fun j => ?_) (hasSum_ite_eq n _) hsum
  have hqj : 0 ≤ ((j : ℝ) + 1) * q j := mul_nonneg (by positivity) (hq.nonneg j)
  have htail := mul_nonneg (pow_nonneg hs.1.le (n + 1)) hqj
  rcases lt_trichotomy j n with hj | rfl | hj
  · rw [ite_eq_right hj.ne, he j hj, sub_self, zero_add]
    exact htail
  · rw [ite_eq_left rfl]
    linarith only [htail]
  · rw [ite_eq_right hj.ne']
    have hu := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hs.1.le hs.2.le (show n + 1 ≤ j from hj)) hqj
    have hl : 0 ≤ ((j : ℝ) + 1) * s ^ j * p j :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hs.1.le j)) (hp.nonneg j)
    linarith only [hl, hu]

theorem Diagonal.unique {p q : ℕ → ℝ} (hp : Diagonal μ w x p) (hq : Diagonal μ w x q)
    (h : Sample μ w x) : p = q := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact le_antisymm (diagonal_next_le hp hq h ih)
      (diagonal_next_le hq hp h fun j hj => (ih j hj).symm)

end CountingBounds.Paper
end
