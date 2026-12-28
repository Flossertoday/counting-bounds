module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scalar inequality (10) and the sharp choice of its parameter

The coefficient estimates use arbitrary mass. Thus the zero measure and
unnormalized endpoints are included, and no division by the mass is needed.
The optimization uses an exact square remainder valid for all real parameters.
-/

namespace CountingBounds.Paper

noncomputable section

def yStar : ℝ := (12 + Real.sqrt 42) / 34

def D (y : ℝ) : ℝ := 1 / 2 + Real.sqrt (1 + 2 * y ^ 2)

def A (y : ℝ) : ℝ := 3 / 2 + y

def b : ℝ := Real.sqrt 42 / 3 - 1

def κ : ℝ := 1 / D yStar

theorem yStar_pos : 0 < yStar := by
  unfold yStar
  positivity

theorem yStar_lt_one : yStar < 1 := by
  unfold yStar
  have hu : Real.sqrt 42 < 7 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

theorem D_pos (y : ℝ) : 0 < D y := by
  unfold D
  positivity

theorem A_pos {y : ℝ} (hy : 0 ≤ y) : 0 < A y := by
  unfold A
  positivity

theorem one_lt_b : 1 < b := by
  unfold b
  have hl : (6 : ℝ) < Real.sqrt 42 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

theorem b_pos : 0 < b := zero_lt_one.trans one_lt_b

theorem κ_pos : 0 < κ := one_div_pos.mpr (D_pos _)

theorem κ_le_one : κ ≤ 1 := by
  apply (div_le_iff₀ (D_pos yStar)).mpr
  have h : 1 ≤ Real.sqrt (1 + 2 * yStar ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow]
    exact le_add_of_nonneg_right (by positivity)
  unfold D
  linarith

theorem κ_mul_D : κ * D yStar = 1 := one_div_mul_cancel (D_pos _).ne'

/-- The defect in the squared supporting line for the denominator.
The zero set is the unique optimal parameter. -/
theorem ratio_sq_gap (y : ℝ) :
    (b * Real.sqrt (1 + 2 * y ^ 2)) ^ 2 - (A y - b / 2) ^ 2 =
      ((3 - b) * y - 1) ^ 2 / 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hb : b ^ 2 = ((3 - b) / 2) ^ 2 + 1 / 2 := by
    unfold b
    linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 42 by norm_num)]
  rw [hb]
  unfold A
  ring

private theorem optimal_line : (3 - b) * yStar = 1 := by
  unfold yStar b
  linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 42 by norm_num)]

theorem A_yStar : A yStar = b * D yStar := by
  have he := ratio_sq_gap yStar
  rw [optimal_line, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_eq_zero] at he
  have hc : 0 < 3 - b := pos_of_mul_pos_left
    (show 0 < (3 - b) * yStar by rw [optimal_line]; exact zero_lt_one) yStar_pos.le
  have h₁ : 0 ≤ A yStar - b / 2 := by
    unfold A
    linarith [yStar_pos]
  have h₂ := mul_nonneg b_pos.le (Real.sqrt_nonneg (1 + 2 * yStar ^ 2))
  unfold D
  linarith only [(sq_eq_sq₀ h₂ h₁).mp he]

theorem κ_mul_A : κ * A yStar = b := by
  rw [A_yStar, mul_left_comm, κ_mul_D, mul_one]

theorem ratio_le_b (y : ℝ) : A y / D y ≤ b := by
  apply (div_le_iff₀ (D_pos y)).mpr
  have h : A y - b / 2 ≤ b * Real.sqrt (1 + 2 * y ^ 2) := by
    apply le_of_sq_le_sq _ (mul_nonneg b_pos.le (Real.sqrt_nonneg _))
    apply sub_nonneg.mp
    rw [ratio_sq_gap]
    positivity
  unfold D
  linarith

theorem ratio_eq_b_iff (y : ℝ) : A y / D y = b ↔ y = yStar := by
  rw [div_eq_iff (D_pos y).ne']
  constructor
  · intro he
    have hs : A y - b / 2 = b * Real.sqrt (1 + 2 * y ^ 2) := by
      rw [he]
      unfold D
      ring
    have hg := ratio_sq_gap y
    rw [hs, sub_self] at hg
    have hz : (3 - b) * y = 1 := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linarith only [hg]
    have hn : 3 - b ≠ 0 := left_ne_zero_of_mul_eq_one optimal_line
    exact mul_left_cancel₀ hn (hz.trans optimal_line.symm)
  · rintro rfl
    exact A_yStar

/-- Sharpness on the parameter range used for the coefficient inequalities. -/
theorem ratio_maximum :
    IsGreatest ((fun y => A y / D y) '' Set.Icc (0 : ℝ) 1) b := by
  refine ⟨⟨yStar, ⟨yStar_pos.le, yStar_lt_one.le⟩, (ratio_eq_b_iff yStar).mpr rfl⟩, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  exact ratio_le_b y

/-- Exact drop of the coefficients in (8) after weighting `d` by `y`. -/
theorem coeff_drop (y : ℝ) (j : ℕ) :
    (1 + ((j : ℝ) + 1) * y) * (1 / 2 : ℝ) ^ j -
      (1 + (((j + 1 : ℕ) : ℝ) + 1) * y) * (1 / 2 : ℝ) ^ (j + 1) =
      (1 + j * y) * (1 / 2 : ℝ) ^ (j + 1) := by
  rw [Nat.cast_succ, pow_succ]
  ring

theorem coeff_drop_le {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (j : ℕ) :
    (1 + j * y) * (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
  have h : 1 + j * y ≤ (2 : ℝ) ^ j := calc
    _ ≤ (1 + y) ^ j := one_add_mul_le_pow (by linarith) j
    _ ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ 2 ^ j * (1 / 2 : ℝ) ^ (j + 1) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 1 / 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num

/-- Supporting line for the coefficient of `p j`, with intercept `A y`. -/
theorem coeff_support {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (j : ℕ) :
    A y - ((j : ℝ) + 1) / 2 ≤ (1 + ((j : ℝ) + 1) * y) * (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero =>
    unfold A
    norm_num
    linarith
  | succ j ih =>
    have h := (coeff_drop y j).le.trans (coeff_drop_le hy hy1 j)
    rw [Nat.cast_succ] at h ⊢
    linarith only [ih, h]

/-- The baseline intensity inequality, with no mass normalization. -/
theorem coeff_mass_le {M R : ℝ} {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hM : HasSum p M) (hR : HasSum (fun j : ℕ => ((j : ℝ) + 1) * p j) R) :
    M ≤ R := by
  refine hasSum_le (fun j : ℕ => ?_) hM hR
  exact le_mul_of_one_le_left (hp j) (le_add_of_nonneg_left (Nat.cast_nonneg j))

/-- The four sums (8), without imposing mass one. -/
theorem coeff_sum_support {y M R m d : ℝ} {p : ℕ → ℝ}
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hp : ∀ j, 0 ≤ p j)
    (hM : HasSum p M)
    (hR : HasSum (fun j : ℕ => ((j : ℝ) + 1) * p j) R)
    (hm : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j * p j) m)
    (hd : HasSum (fun j : ℕ => ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j * p j) d) :
    A y * M - R / 2 ≤ m + y * d := by
  refine hasSum_le ?_ ((hM.mul_left (A y)).sub (hR.div_const 2)) (hm.add (hd.mul_left y))
  intro j
  linarith only [mul_le_mul_of_nonneg_right (coeff_support hy hy1 j) (hp j)]

/-- The supporting half-plane for the projected two-copy norm from (9). -/
theorem projection_support {y R U d : ℝ} (hR : 0 ≤ R)
    (hsq : U ^ 2 + d ^ 2 / 2 ≤ R ^ 2) :
    U + y * d ≤ Real.sqrt (1 + 2 * y ^ 2) * R := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (1 + 2 * y ^ 2) * (U ^ 2 + d ^ 2 / 2) := by
      linarith only [sq_nonneg (2 * y * U - d)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Equation (10) at arbitrary mass, including the vanishing endpoint. -/
theorem scalar_bound {y M R S U m d : ℝ} (hR : 0 ≤ R) (hm : m ≤ S)
    (hmd : A y * M - R / 2 ≤ m + y * d) (hsq : U ^ 2 + d ^ 2 / 2 ≤ R ^ 2) :
    U - S ≤ D y * R - A y * M := by
  unfold D
  linarith only [projection_support (y := y) hR hsq, hm, hmd]

end

end CountingBounds.Paper
