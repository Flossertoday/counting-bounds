module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-!
# Integer certificates for a ten-weight two-copy bound
-/

noncomputable section
namespace CountingBounds.TwoCopy
open MeasureTheory Filter Real
open scoped ENNReal Topology

/- The integer data are thousandths. No search code or file reader is trusted. -/
def weight (j : ℕ) : ℕ :=
  [0,865,1354,1551,1525,1416,1344,1168,1011,621,464][j]?.getD 0

def allotment (n : ℕ) : List ℕ :=
  match n with
  | 0 => []
  | 1 => []
  | 2 => [671]
  | 3 => [670,934]
  | 4 => [669,1143,401]
  | 5 => [668,1353,714,348]
  | 6 => [668,1564,1028,655,403]
  | 7 => [668,1775,1343,995,774,591]
  | 8 => [667,1987,1658,1346,1138,998,629]
  | 9 => [667,2200,1973,1698,1494,1353,937,805]
  | 10 => [667,2414,2288,2050,1846,1691,1256,962,531]
  | 11 => [667,2629,2603,2402,2195,2022,1577,1221,737]
  | 12 => [667,2844,2918,2753,2541,2349,1898,1508,1011]
  | _ => [660,3050,3230,3100,2880,2670,2210,1800,1220]

def budget (n j : ℕ) := ((allotment n)[j]?).getD 0

def denom (n j : ℕ) : ℤ := 4 * ↑(max 1 (budget n (j-2)))

/-- 12000 times the quadratic in s = r-1, after charging the outgoing edge,
then clearing the remaining denominator for the constant term only. -/
def alpha (j : ℕ) : ℤ := 12 * ↑(weight j)

def beta (n j : ℕ) : ℤ :=
  12 * (1000 * (n:ℤ) - ((n:ℤ)+j)*weight j + (j:ℤ)*weight (j-1))

def gamma (n j : ℕ) : ℤ :=
  (8000*((n:ℤ)-1) - 12*(((n:ℤ)+j+1)*weight j - (j:ℤ)*weight (j-1))
   + 3*(((n:ℤ)-j+1)*((n:ℤ)-j+2)*weight j + ((j:ℤ)+1)*((j:ℤ)+2)*weight (j+2))
   - 12*((n:ℤ)-j)*budget n j) * denom n j
   - 3*(weight j:ℤ)^2*j*((j:ℤ)-1)*((n:ℤ)-j+1)

def margin (n j : ℕ) : ℤ :=
  4 * alpha j * gamma n j - beta n j ^ 2 * denom n j

def good (n j : ℕ) : Prop :=
  0 ≤ gamma n j ∧ (0 ≤ beta n j ∨ 0 ≤ margin n j)

instance (n j : ℕ) : Decidable (good n j) := by unfold good; infer_instance

def increasingCoeffs (f : ℕ → ℤ) : Prop :=
  0 ≤ f 13 ∧ 0 ≤ 4 * f 14 - f 15 - 3 * f 13 ∧ 0 ≤ f 15 - 2 * f 14 + f 13

instance (f : ℕ → ℤ) : Decidable (increasingCoeffs f) := by
  unfold increasingCoeffs
  infer_instance

set_option maxHeartbeats 3000000 in
theorem small_rows : ∀ n : Fin 13, ∀ j : Fin 11, j.val ≤ n.val → good n.val j.val := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem tail_rows : ∀ j : Fin 11,
    increasingCoeffs (fun n => gamma n j.val) ∧
    (increasingCoeffs (fun n => beta n j.val) ∨ increasingCoeffs (fun n => margin n j.val)) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem small_budgets : ∀ n : Fin 13, ∀ j : Fin 9,
    j.val + 2 ≤ n.val → 0 < budget n.val j.val := by
  decide +kernel

theorem tail_budgets : ∀ j : Fin 9, 0 < budget 13 j.val := by decide +kernel

theorem tail_fixed (n j : ℕ) (hn : 13 ≤ n) : budget n j = budget 13 j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  rfl

theorem weight_zero (j : ℕ) (hj : 11 ≤ j) : weight j = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  rfl

theorem budget_zero (n j : ℕ) (hj : 9 ≤ j) : budget n j = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  by_cases h : 13 ≤ n
  · rw [tail_fixed n _ h]
    rfl
  · have h' : n ≤ 12 := by omega
    interval_cases n <;> rfl

end CountingBounds.TwoCopy
end

/-!
# From the finite row checks to every intensity and total degree
-/

noncomputable section
namespace CountingBounds.TwoCopy
open MeasureTheory Filter Real
open scoped ENNReal Topology

/-- This identity recovers a quadratic from its first three samples. -/
def quadraticAt (f : ℕ → ℤ) (n : ℕ) : Prop :=
  2 * f n = 2*f 13 + (4*f 14 - f 15 - 3*f 13)*((n:ℤ)-13) +
              (f 15 - 2*f 14 + f 13)*((n:ℤ)-13)^2

theorem nonneg_at {f : ℕ → ℤ} {n : ℕ} (hn : 13 ≤ n)
    (hf : increasingCoeffs f) (h : quadraticAt f n) : 0 ≤ f n := by
  obtain ⟨a,b,c⟩ := hf
  have hx : 0 ≤ (n:ℤ) - 13 := by omega
  have hi := mul_nonneg b hx
  have hj := mul_nonneg c (sq_nonneg ((n:ℤ)-13))
  unfold quadraticAt at h
  omega

set_option maxHeartbeats 1200000 in
theorem rows (n j : ℕ) (hj : j ≤ 10) (hj' : j ≤ n) : good n j := by
  by_cases hn : 13 ≤ n
  · have ht := tail_rows ⟨j, by omega⟩
    constructor
    · refine nonneg_at (f := fun n => gamma n j) hn ht.1 ?_
      simp only [quadraticAt,gamma,denom,tail_fixed n _ hn,
        tail_fixed 14 _ (by decide),tail_fixed 15 _ (by decide)]
      push_cast
      ring
    rcases ht.2 with h|h
    · left
      refine nonneg_at (f := fun n => beta n j) hn h ?_
      simp only [quadraticAt,beta]
      push_cast
      ring
    · right
      refine nonneg_at (f := fun n => margin n j) hn h ?_
      simp only [quadraticAt,margin,gamma,beta,denom,tail_fixed n _ hn,
        tail_fixed 14 _ (by decide),tail_fixed 15 _ (by decide)]
      push_cast
      ring
  · exact small_rows ⟨n,by omega⟩ ⟨j,by omega⟩ hj'

theorem budget_pos {n j : ℕ} (h : j + 2 ≤ n) (hj : j ≤ 8) : 0 < budget n j := by
  by_cases hn : 13 ≤ n
  · rw [tail_fixed n j hn]
    exact tail_budgets ⟨j,by omega⟩
  · exact small_budgets ⟨n,by omega⟩ ⟨j,by omega⟩ h

theorem unitBound : ∀ j : Fin 11, weight j.val ≤ 1551 := by decide +kernel

theorem weight_bound (j : ℕ) : weight j ≤ 1551 := by
  by_cases hj : j ≤ 10
  · exact unitBound ⟨j,by omega⟩
  · rw [weight_zero j (by omega)]
    decide

theorem denom_pos (n j : ℕ) : 0 < denom n j := by
  unfold denom
  have : 0 < max 1 (budget n (j-2)) := by omega
  positivity

theorem poly_nonneg {a b c d x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d)
    (h : 0 ≤ b ∨ b^2*d ≤ 4*a*c) (hx : 0 ≤ x) :
    0 ≤ a*x^2 + b*x + c/d := by
  rcases h with hb|hb
  · positivity
  by_cases hz : a = 0
  · rw [hz] at hb
    have h₁ : b^2 = 0 := by
      by_contra! he
      have h₂ : 0 < b^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm he)
      linarith [mul_pos h₂ hd]
    have h₃ : b = 0 := sq_eq_zero_iff.mp h₁
    rw [h₃]
    positivity
  have hap := ha.lt_of_ne (Ne.symm hz)
  have h₀ := (le_div_iff₀ hd).mpr hb
  apply le_of_mul_le_mul_left _ (show 0 < 4*a by positivity)
  rw [mul_div_assoc] at h₀
  linarith only [h₀, sq_nonneg (2*a*x+b)]

theorem allocated (n j : ℕ) (hj : j ≤ 10) (hj' : j ≤ n) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (alpha j:ℝ)*x^2 + (beta n j:ℝ)*x + (gamma n j:ℝ)/denom n j := by
  obtain ⟨hc,hb⟩ := rows n j hj hj'
  apply poly_nonneg _ _ _ _ hx
  · unfold alpha; positivity
  · exact_mod_cast hc
  · exact_mod_cast denom_pos n j
  · rcases hb with h|h
    · left; exact_mod_cast h
    · right
      unfold margin at h
      exact_mod_cast sub_nonneg.mp h

end CountingBounds.TwoCopy
end

/-!
# Diagonal domination after a zero-mean correction
-/

noncomputable section
namespace CountingBounds.TwoCopy
open MeasureTheory Filter Real
open scoped ENNReal Topology

def u (j : ℕ) : ℝ := (weight j : ℝ) / 1000

theorem u_nonneg (j : ℕ) : 0 ≤ u j := by unfold u; positivity

theorem u_bound (j : ℕ) : u j ≤ 1551/1000 := by
  unfold u
  exact div_le_div_of_nonneg_right (by exact_mod_cast weight_bound j) (by norm_num)

/-- The block diagonal at c=4/3, before adding a zero-mean multiplier. -/
def diag (r : ℝ) (n j : ℕ) : ℝ :=
  2*r*(r-4/3) + (r^2-r*(n+j+2))*u j + r*j*u (j-1) +
    (((n:ℝ)-j+1)*((n:ℝ)-j+2)*u j + (j+1:ℝ)*(j+2:ℝ)*u (j+2))/4

def corrected (r : ℝ) (n j : ℕ) : ℝ :=
  diag r n j + (r-1/3)*((n:ℝ)+2-2*r)

/-- Charge to the lower endpoint of the edge j → j+2. -/
def lo (n j : ℕ) : ℝ := ((n:ℝ)-j)*budget n j/1000

/-- Charge to j for the edge j-2 → j, with zero charge on the first two rows. -/
def hi (n j : ℕ) : ℝ :=
  3*(weight j:ℝ)^2*j*((j:ℝ)-1)*((n:ℝ)-j+1)/(12000*denom n j)

set_option maxHeartbeats 800000 in
theorem identity (r : ℝ) (n j : ℕ) :
    12000 * (corrected r n j - lo n j - hi n j) =
      (alpha j:ℝ)*(r-1)^2 + (beta n j:ℝ)*(r-1) + (gamma n j:ℝ)/denom n j := by
  have hd : (0:ℝ) < denom n j := by exact_mod_cast denom_pos n j
  unfold corrected diag u lo hi alpha beta gamma
  push_cast
  field_simp
  ring

theorem cover (r : ℝ) (hr : 1 ≤ r) (n j : ℕ) (hj : j ≤ n) :
    lo n j + hi n j ≤ corrected r n j := by
  by_cases hh : j ≤ 10
  · linarith only [allocated n j hh hj (r-1) (by linarith),identity r n j]
  · have hw : u j = 0 := by unfold u; rw [weight_zero j (by omega)]; simp
    have hw' : u (j+2) = 0 := by unfold u; rw [weight_zero (j+2) (by omega)]; simp
    have hn : 11 ≤ (n:ℝ) := by exact_mod_cast (show 11 ≤ n by omega)
    have h := mul_nonneg (show 0 ≤ r*(j:ℝ) from mul_nonneg (by linarith) (Nat.cast_nonneg j))
      (u_nonneg (j-1))
    unfold corrected diag lo hi
    rw [hw,hw',budget_zero n j (by omega),weight_zero j (by omega)]
    push_cast
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero,zero_mul,zero_div]
    linarith only [h,hn,mul_nonneg (show 0 ≤ r-1 by linarith) (Nat.cast_nonneg (α := ℝ) n)]

end CountingBounds.TwoCopy
end

/-!
# Pairwise charges bound the two off-diagonal entries with no phase assumption
-/

noncomputable section
namespace CountingBounds.TwoCopy
open MeasureTheory Filter Real
open scoped ENNReal Topology

def rad (n j : ℕ) : ℝ :=
  ((j:ℝ)+1)*(j+2)*((n:ℝ)-j)*((n:ℝ)-j-1)

def loss (n j : ℕ) (y : ℝ) := u (j+2)/2 * √(rad n j) * y

theorem lo_nonneg (n j : ℕ) (hj : j ≤ n) : 0 ≤ lo n j := by
  have : (j:ℝ) ≤ n := by exact_mod_cast hj
  unfold lo
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr this) (Nat.cast_nonneg _)) (by norm_num)

theorem hi_nonneg (n j : ℕ) (hj : j ≤ n) : 0 ≤ hi n j := by
  by_cases hz : j = 0
  · subst j; simp [hi]
  have h₁ : 0 ≤ (j:ℝ)-1 := by
    apply sub_nonneg.mpr; exact_mod_cast (show 1 ≤ j by omega)
  have h₂ : 0 ≤ (n:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hj)
  have h₃ : (0:ℝ) < denom n j := by exact_mod_cast denom_pos n j
  unfold hi
  positivity

theorem rad_nonneg {n j : ℕ} (h : j+2 ≤ n) : 0 ≤ rad n j := by
  have : (j:ℝ)+2 ≤ n := by exact_mod_cast h
  have h₁ : 0 ≤ (n:ℝ)-j := by linarith
  have h₂ : 0 ≤ (n:ℝ)-j-1 := by linarith
  unfold rad
  positivity

set_option maxHeartbeats 400000 in
theorem allocation {n j : ℕ} (h : j+2 ≤ n) :
    4 * lo n j * hi n (j+2) = (u (j+2)/2)^2 * rad n j := by
  by_cases hj : j ≤ 8
  · have hb := budget_pos h hj
    have hbr : 0 < (budget n j:ℝ) := by exact_mod_cast hb
    unfold lo hi denom u rad
    rw [Nat.add_sub_cancel, max_eq_right hb]
    push_cast
    field_simp
    ring
  · unfold lo hi u
    rw [weight_zero (j+2) (by omega)]
    simp

theorem edge_bound {n j : ℕ} (h : j+2 ≤ n) {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y^2 ≤ a*b) :
    loss n j y ≤ lo n j * a + hi n (j+2) * b := by
  have hq : (loss n j y)^2 ≤ 4 * (lo n j * a) * (hi n (j+2) * b) := by
    unfold loss
    rw [mul_pow, mul_pow,Real.sq_sqrt (rad_nonneg h),← allocation h]
    have hl := lo_nonneg n j (by omega)
    have hh := hi_nonneg n (j+2) h
    exact (mul_le_mul_of_nonneg_left hy (show 0 ≤ 4 * lo n j * hi n (j+2) by positivity)).trans
      (le_of_eq (by ring))
  have hn := mul_nonneg (lo_nonneg n j (by omega)) ha
  have hm := mul_nonneg (hi_nonneg n (j+2) h) hb
  nlinarith only [hn,hm,hq,sq_nonneg (lo n j * a - hi n (j+2) * b)]

theorem edge_all (n : ℕ) (x y : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hz : ∀ j, n < j → x j = 0)
    (hc : ∀ j, (y j)^2 ≤ x j * x (j+2)) (j : ℕ) (hj : j ≤ n) :
    loss n j (y j) ≤ lo n j * x j + hi n (j+2) * x (j+2) := by
  by_cases h : j+2 ≤ n
  · exact edge_bound h (hx _) (hx _) (hc j)
  · have hy := hc j
    rw [hz (j+2) (by omega),mul_zero] at hy
    have he := sq_eq_zero_iff.mp (hy.antisymm (sq_nonneg _))
    simpa [loss,he,hz (j+2) (by omega)] using mul_nonneg (lo_nonneg n j hj) (hx j)

end CountingBounds.TwoCopy
end

/-!
# Nonnegativity of the corrected quadratic form on each total-degree block
-/

noncomputable section
namespace CountingBounds.TwoCopy
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Finset
open scoped InnerProductSpace

theorem shift_sum (n : ℕ) (x : ℕ → ℝ) (hz : ∀ j, n < j → x j = 0) :
    ∑ j ∈ range (n+1), hi n (j+2) * x (j+2) = ∑ j ∈ range (n+1), hi n j * x j := by
  let f := fun j => hi n j * x j
  have h := sum_range_add f 2 (n+1)
  rw [Nat.add_comm 2 (n+1),sum_range_add f (n+1) 2] at h
  have h₀ : ∑ j ∈ range 2, f j = 0 := by simp [sum_range_succ,f,hi]
  have h₁ : ∑ j ∈ range 2, f (n+1+j) = 0 :=
    sum_eq_zero fun j _ => by simp only [f,hz (n+1+j) (by omega),mul_zero]
  rw [h₀,h₁,zero_add,add_zero] at h
  rw [← show ∑ j ∈ range (n+1), f j = ∑ j ∈ range (n+1), hi n j * x j from rfl,h]
  exact sum_congr rfl fun j _ => by rw [Nat.add_comm j 2]

/-- Coherences are retained. No independent multiplier on individual parity classes. -/
theorem block (n : ℕ) (r : ℝ) (hr : 1 ≤ r) (x y : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hz : ∀ j, n < j → x j = 0) (hc : ∀ j, (y j)^2 ≤ x j * x (j+2)) :
    0 ≤ (∑ j ∈ range (n+1), (diag r n j * x j - loss n j (y j))) +
      (r-1/3)*((n:ℝ)+2-2*r)*(∑ j ∈ range (n+1), x j) := by
  have he := sum_le_sum (s := range (n+1)) fun j hj =>
    edge_all n x y hx hz hc j (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [sum_add_distrib, shift_sum n x hz, ← sum_add_distrib] at he
  have h := he.trans (sum_le_sum (g := fun j => corrected r n j * x j) fun j hj => by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (cover r hr n j (Nat.le_of_lt_succ (mem_range.mp hj))) (hx _))
  simp only [corrected,add_mul,sum_add_distrib,← mul_sum] at h
  rw [sum_sub_distrib]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Apply to a Gram factor over the reals. Complex amplitudes can be
viewed in their underlying real Hilbert space, taking Re of the coherence. -/
theorem gram (n : ℕ) (r : ℝ) (hr : 1 ≤ r) (a : ℕ → E) (hz : ∀ j, n < j → a j = 0) :
    0 ≤ (∑ j ∈ range (n+1), (diag r n j * ‖a j‖^2 - loss n j ⟪a j, a (j+2)⟫_ℝ)) +
      (r-1/3)*((n:ℝ)+2-2*r)*(∑ j ∈ range (n+1), ‖a j‖^2) := by
  apply block n r hr (fun j => ‖a j‖^2) (fun j => ⟪a j, a (j+2)⟫_ℝ) (fun _ => sq_nonneg _)
  · intro j hj
    simp [hz j hj]
  · intro j
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (a j) (a (j+2))) 2
    rwa [sq_abs,mul_pow] at h

end CountingBounds.TwoCopy
end

/-!
# The exact click term as a sum of two-step coherences
-/

noncomputable section
namespace CountingBounds.TwoCopy
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def plusSq (n j : ℕ) : ℝ := ((n:ℝ)-j+1)*((n:ℝ)-j+2)
def minusSq (j : ℕ) : ℝ := (j:ℝ)*((j:ℝ)-1)

/-- Multiplication by z₁ z₂ in the sum and difference coordinates. -/
def click (n : ℕ) (x : ℕ → E) (j : ℕ) : E :=
  (1/2:ℝ) • (√(plusSq n j) • x j - √(minusSq j) • x (j-2))

def mass (n : ℕ) (x : ℕ → E) := ∑ j ∈ range (n+1), ‖x j‖^2
def weightSum (n : ℕ) (x : ℕ → E) := ∑ j ∈ range (n+1), u j * ‖x j‖^2

def upper (n j : ℕ) (x : ℕ → E) := u j * plusSq n j * ‖x j‖^2/4

def lower (n j : ℕ) (x : ℕ → E) :=
  u (j+2)*minusSq (j+2)*‖x j‖^2/4 - loss n j ⟪x j, x (j+2)⟫_ℝ

theorem norm_root (t : ℝ) (ht : 0 ≤ t) (a : E) : ‖√t • a‖^2 = t*‖a‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht]

theorem plus_pos (n j : ℕ) (hj : j ≤ n + 2) : 0 ≤ plusSq n j := by
  unfold plusSq
  by_cases h : j = n+2
  · subst j; push_cast; ring_nf; exact le_rfl
  have hle : (j:ℝ) ≤ n+1 := by exact_mod_cast (show j ≤ n+1 by omega)
  exact mul_nonneg (by linarith) (by linarith)

theorem rad_eq (n j : ℕ) :
    √(rad n j) = √(plusSq n (j+2))*√(minusSq (j+2)) := by
  have h : 0 ≤ minusSq (j+2) := by unfold minusSq; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [← Real.sqrt_mul' _ h]
  congr 1
  unfold rad plusSq minusSq
  push_cast
  ring

theorem click_first (n : ℕ) (x : ℕ → E) (j : ℕ) (hj : j < 2) :
    u j * ‖click n x j‖^2 = upper n j x := by
  have hz : minusSq j = 0 := by interval_cases j <;> norm_num [minusSq]
  unfold upper click
  rw [hz,Real.sqrt_zero,zero_smul,sub_zero,norm_smul,mul_pow,norm_root _
    (plus_pos n j (by omega))]
  norm_num
  ring

theorem click_two (n : ℕ) (x : ℕ → E) (j : ℕ) (hj : j ≤ n) :
    u (j+2) * ‖click n x (j+2)‖^2 = upper n (j+2) x + lower n j x := by
  have h : 0 ≤ minusSq (j+2) := by unfold minusSq; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
  unfold upper lower click loss
  rw [rad_eq,norm_smul,mul_pow,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (x (j+2)),norm_root _ (plus_pos n _ (by omega)),norm_root _ h,Nat.add_sub_cancel]
  norm_num
  ring

theorem click_sum (n : ℕ) (x : ℕ → E) (hz : ∀ j, n < j → x j = 0) :
    weightSum (n+2) (click n x) = ∑ j ∈ range (n+1), (upper n j x + lower n j x) := by
  let f := fun j => u j * ‖click n x j‖^2
  let g := fun j => upper n j x
  have h₁ : ∑ j ∈ range 2, f j = ∑ j ∈ range 2, g j := by
    exact sum_congr rfl fun j hj => click_first n x j (mem_range.mp hj)
  have h₂ : ∑ j ∈ range (n+1), f (2+j) =
      ∑ j ∈ range (n+1), (g (2+j) + lower n j x) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.add_comm 2 j]
    exact click_two n x j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hz' : ∑ j ∈ range 2, g (n+1+j) = 0 :=
    sum_eq_zero fun j _ => by simp [g,upper,hz (n+1+j) (by omega)]
  change ∑ j ∈ range (n+2+1), f j = _
  rw [show n+2+1 = 2+(n+1) by omega, sum_range_add,h₁,h₂,sum_add_distrib,
    ←add_assoc,← sum_range_add,Nat.add_comm 2 (n+1),sum_range_add,hz',add_zero,
    sum_add_distrib]

end CountingBounds.TwoCopy
end

/-!
# Exact unnormalised block identity and the estimates needed to sum it
-/

noncomputable section
namespace CountingBounds.TwoCopy
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pullback of the unnormalised silent operator on the diagonal observable. -/
def silentDiag (n j : ℕ) :=
  ((n:ℝ)-j)*u j + j*u (j-1) - 2*((n:ℝ)+1)*u j

def silent (n : ℕ) (x : ℕ → E) :=
  ∑ j ∈ range (n+1), silentDiag n j * ‖x j‖^2

theorem exactTrace (r : ℝ) (n : ℕ) (x : ℕ → E) (hz : ∀ j, n < j → x j = 0) :
    (∑ j ∈ range (n+1), (diag r n j * ‖x j‖^2 - loss n j ⟪x j, x (j+2)⟫_ℝ)) =
      2*r*(r-4/3)*mass n x + r*silent n x + r^2*weightSum n x +
        weightSum (n+2) (click n x) := by
  rw [click_sum n x hz]
  simp only [mass,silent,weightSum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold upper lower diag silentDiag plusSq minusSq
  push_cast
  ring

theorem correctedTrace (r : ℝ) (hr : 1 ≤ r) (n : ℕ) (x : ℕ → E)
    (hz : ∀ j, n < j → x j = 0) :
    0 ≤ 2*r*(r-4/3)*mass n x + r*silent n x + r^2*weightSum n x +
        weightSum (n+2) (click n x) + (r-1/3)*((n:ℝ)+2-2*r)*mass n x := by
  rw [← exactTrace r n x hz]
  exact gram n r hr x hz

end CountingBounds.TwoCopy
end
