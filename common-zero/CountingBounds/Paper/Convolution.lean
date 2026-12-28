module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

/-!
# The two-copy bound with both endpoints removed

The coefficients here are those of ordinary powers, without square roots of factorials.
On the antidiagonal of degree `n` the squared projection weights are
`n.choose j / 2 ^ n`. Removing both endpoints lowers their sum by `2 / 2 ^ n`
in every positive degree. The degree-zero term vanishes separately.
-/

noncomputable section
namespace CountingBounds.Paper
open Finset

def coeffEnergy (a : ℕ → ℂ) (j : ℕ) : ℝ := (j.factorial : ℝ) * ‖a j‖ ^ 2

def halfEnergy (a : ℕ → ℂ) (j : ℕ) : ℝ := coeffEnergy a j / 2 ^ j

def cauchyCoeff (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ ij ∈ antidiagonal n, a ij.1 * b ij.2

theorem coeffEnergy_nonneg (a : ℕ → ℂ) (j : ℕ) : 0 ≤ coeffEnergy a j := by
  unfold coeffEnergy
  positivity

theorem halfEnergy_nonneg (a : ℕ → ℂ) (j : ℕ) : 0 ≤ halfEnergy a j :=
  div_nonneg (coeffEnergy_nonneg _ _) (by positivity)

variable {a b : ℕ → ℂ}

theorem halfEnergy_summable (ha : Summable (coeffEnergy a)) : Summable (halfEnergy a) :=
  Summable.of_nonneg_of_le (halfEnergy_nonneg a)
    (fun j => div_le_self (coeffEnergy_nonneg _ _) (one_le_pow₀ (by norm_num))) ha

private theorem binomial_total (n : ℕ) :
    ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) = 2 ^ n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact_mod_cast Nat.sum_range_choose n

private theorem binomial_factor (n : ℕ) (ij : ℕ × ℕ) (hij : ij ∈ antidiagonal n) :
    (n.choose ij.1 : ℝ) * ij.1.factorial * ij.2.factorial = n.factorial := by
  have he : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
  have h := Nat.choose_mul_factorial_mul_factorial (show ij.1 ≤ n by omega)
  rw [show n - ij.1 = ij.2 by omega] at h
  exact_mod_cast h

/-- Cauchy-Schwarz applies on any subset of a fixed total degree. -/
private theorem convolution_subset (a b : ℕ → ℂ) {n : ℕ} {s : Finset (ℕ × ℕ)}
    (hs : s ⊆ antidiagonal n) :
    (n.factorial : ℝ) * ‖∑ ij ∈ s, a ij.1 * b ij.2‖ ^ 2 ≤
      (∑ ij ∈ s, (n.choose ij.1 : ℝ)) *
      ∑ ij ∈ s, coeffEnergy a ij.1 * coeffEnergy b ij.2 := by
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun ij => ‖a ij.1 * b ij.2‖)
    (f := fun ij => (n.choose ij.1 : ℝ) / n.factorial)
    (g := fun ij => coeffEnergy a ij.1 * coeffEnergy b ij.2)
    (fun _ _ => by positivity)
    (fun _ _ => mul_nonneg (coeffEnergy_nonneg _ _) (coeffEnergy_nonneg _ _))
    (by
      intro ij hij
      rw [div_mul_eq_mul_div, le_div_iff₀ hn, norm_mul, mul_pow, coeffEnergy, coeffEnergy]
      exact le_of_eq (by rw [← binomial_factor n ij (hs hij)]; ring))
  have ht := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le s (fun ij => a ij.1 * b ij.2)) 2
  have h := mul_le_mul_of_nonneg_left (ht.trans hcs) hn.le
  rw [← mul_assoc (n.factorial : ℝ), mul_sum _ _ (n.factorial : ℝ)] at h
  simpa only [mul_div_cancel₀ _ hn.ne'] using h

theorem convolution_row_le (a b : ℕ → ℂ) (n : ℕ) :
    halfEnergy (cauchyCoeff a b) n ≤
      ∑ ij ∈ antidiagonal n, coeffEnergy a ij.1 * coeffEnergy b ij.2 := by
  have h := convolution_subset a b (Subset.refl (antidiagonal n))
  rw [binomial_total, mul_comm ((2 : ℝ) ^ n)] at h
  exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mpr h

private theorem halfEnergy_row (a b : ℕ → ℂ) (n : ℕ) :
    (∑ ij ∈ antidiagonal n, halfEnergy a ij.1 * halfEnergy b ij.2) =
      (∑ ij ∈ antidiagonal n, coeffEnergy a ij.1 * coeffEnergy b ij.2) / 2 ^ n := by
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  have he : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
  rw [halfEnergy, halfEnergy, ← mul_div_mul_comm, ← pow_add, he, div_eq_mul_inv]

/-- The exact missing endpoint weight in each positive degree is `2 / 2 ^ n`.
The degree-zero term is zero on both sides. -/
theorem convolution_row_le_of_zero (ha0 : a 0 = 0) (hb0 : b 0 = 0) (n : ℕ) :
    halfEnergy (cauchyCoeff a b) n +
      2 * (∑ ij ∈ antidiagonal n, halfEnergy a ij.1 * halfEnergy b ij.2) ≤
      ∑ ij ∈ antidiagonal n, coeffEnergy a ij.1 * coeffEnergy b ij.2 := by
  by_cases hn : n = 0
  · simp [hn, halfEnergy, coeffEnergy, cauchyCoeff, ha0]
  have h0 : (0, n) ∈ antidiagonal n := by simp
  have h1 : (n, 0) ∈ (antidiagonal n).erase (0, n) := by simp [hn]
  have hs : ((antidiagonal n).erase (0, n)).erase (n, 0) ⊆ antidiagonal n :=
    (erase_subset _ _).trans (erase_subset _ _)
  have h := convolution_subset a b hs
  rw [sum_erase_eq_sub (f := fun ij => (n.choose ij.1 : ℝ)) h1,
    sum_erase_eq_sub (f := fun ij => (n.choose ij.1 : ℝ)) h0, binomial_total,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one] at h
  rw [sum_erase _ (f := fun ij : ℕ × ℕ => a ij.1 * b ij.2) (a := (n, 0)) (by simp [hb0]),
    sum_erase _ (f := fun ij : ℕ × ℕ => a ij.1 * b ij.2) (a := (0, n)) (by simp [ha0]),
    sum_erase _ (f := fun ij : ℕ × ℕ => coeffEnergy a ij.1 * coeffEnergy b ij.2)
      (a := (n, 0)) (by simp [coeffEnergy, hb0]),
    sum_erase _ (f := fun ij : ℕ × ℕ => coeffEnergy a ij.1 * coeffEnergy b ij.2)
      (a := (0, n)) (by simp [coeffEnergy, ha0])] at h
  rw [halfEnergy_row, halfEnergy, coeffEnergy, cauchyCoeff, ← mul_div_assoc,
    ← add_div, div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)]
  exact (add_le_add_left h _).trans_eq (by ring)

private theorem product_rows {f g : ℕ → ℝ} {x y : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hx : HasSum f x) (hy : HasSum g y) :
    HasSum (fun n => ∑ ij ∈ antidiagonal n, f ij.1 * g ij.2) (x * y) := by
  have h := hx.summable.mul_of_nonneg hy.summable hf hg
  have he := hx.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hy.summable h
  rw [hx.tsum_eq, hy.tsum_eq] at he
  rw [he]
  exact (summable_sum_mul_antidiagonal_of_summable_mul h).hasSum

theorem convolution_summable (ha : Summable (coeffEnergy a)) (hb : Summable (coeffEnergy b)) :
    Summable (halfEnergy (cauchyCoeff a b)) :=
  .of_nonneg_of_le (halfEnergy_nonneg _) (convolution_row_le a b)
    (product_rows (coeffEnergy_nonneg a) (coeffEnergy_nonneg b) ha.hasSum hb.hasSum).summable

variable {A B S ma mb : ℝ}

/-- The squared mass of the projected product is bounded by the full product mass. -/
theorem convolution_le (ha : HasSum (coeffEnergy a) A) (hb : HasSum (coeffEnergy b) B)
    (hs : HasSum (halfEnergy (cauchyCoeff a b)) S) : S ≤ A * B :=
  hasSum_le (convolution_row_le a b) hs
    (product_rows (coeffEnergy_nonneg a) (coeffEnergy_nonneg b) ha hb)

/-- The two missing endpoints give the deficit in (9), with no normalization assumption. -/
theorem convolution_le_of_zero (ha : HasSum (coeffEnergy a) A) (hb : HasSum (coeffEnergy b) B)
    (hs : HasSum (halfEnergy (cauchyCoeff a b)) S)
    (hma : HasSum (halfEnergy a) ma) (hmb : HasSum (halfEnergy b) mb)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    S + 2 * ma * mb ≤ A * B := by
  rw [mul_assoc]
  exact hasSum_le (convolution_row_le_of_zero ha0 hb0)
    (hs.add ((product_rows (halfEnergy_nonneg a) (halfEnergy_nonneg b) hma hmb).mul_left 2))
    (product_rows (coeffEnergy_nonneg a) (coeffEnergy_nonneg b) ha hb)

end CountingBounds.Paper
end

/-!
# Multiplication by the variable in the two-copy bound

We use ordinary polynomial coefficients throughout. The new coefficient of degree
`j + 1` has energy `(j + 1) * coeffEnergy P.coeff j`. The half-weighted
energy gains one further factor of `1 / 2`, giving the deficit `d * e / 2`
for two possibly different polynomials.
-/

noncomputable section
namespace CountingBounds.Paper
open Polynomial

theorem polyEnergy_hasSum (P : Polynomial ℂ) :
    HasSum (coeffEnergy P.coeff) (∑ j ∈ P.support, coeffEnergy P.coeff j) :=
  hasSum_sum_of_ne_finset_zero fun _ hj => by simp [coeffEnergy, notMem_support_iff.mp hj]

theorem polyHalf_hasSum (P : Polynomial ℂ) :
    HasSum (halfEnergy P.coeff) (∑ j ∈ P.support, halfEnergy P.coeff j) :=
  hasSum_sum_of_ne_finset_zero fun _ hj => by
    simp [halfEnergy, coeffEnergy, notMem_support_iff.mp hj]

theorem polyWeight_hasSum (P : Polynomial ℂ) (w : ℕ → ℝ) :
    HasSum (fun j => w j * coeffEnergy P.coeff j)
      (∑ j ∈ P.support, w j * coeffEnergy P.coeff j) :=
  hasSum_sum_of_ne_finset_zero fun _ hj => by simp [coeffEnergy, notMem_support_iff.mp hj]

theorem poly_mul_coeff (P Q : Polynomial ℂ) :
    (P * Q).coeff = cauchyCoeff P.coeff Q.coeff :=
  funext (Polynomial.coeff_mul P Q)

theorem halfEnergy_eq_weight (a : ℕ → ℂ) (j : ℕ) :
    halfEnergy a j = (1 / 2 : ℝ) ^ j * coeffEnergy a j := by
  rw [halfEnergy, one_div, inv_pow, div_eq_mul_inv, mul_comm]

theorem poly_X_energy_succ (P : Polynomial ℂ) (j : ℕ) :
    coeffEnergy (X * P).coeff (j + 1) = ((j : ℝ) + 1) * coeffEnergy P.coeff j := by
  rw [coeffEnergy, coeff_X_mul, Nat.factorial_succ, coeffEnergy, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_assoc]

theorem poly_X_half_succ (P : Polynomial ℂ) (j : ℕ) :
    halfEnergy (X * P).coeff (j + 1) =
      ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j * coeffEnergy P.coeff j / 2 := by
  rw [halfEnergy_eq_weight, poly_X_energy_succ, pow_succ]
  ring

variable {P Q : Polynomial ℂ} {M N R T d e S : ℝ}

theorem poly_X_energy (h : HasSum (fun j : ℕ => ((j : ℝ) + 1) * coeffEnergy P.coeff j) R) :
    HasSum (coeffEnergy (X * P).coeff) R := by
  have hz : coeffEnergy (X * P).coeff 0 = 0 := by simp [coeffEnergy]
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hz, sub_zero]
  exact h.congr_fun (poly_X_energy_succ P)

theorem poly_X_half
    (h : HasSum (fun j : ℕ => ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j * coeffEnergy P.coeff j) d) :
    HasSum (halfEnergy (X * P).coeff) (d / 2) := by
  have hz : halfEnergy (X * P).coeff 0 = 0 := by simp [halfEnergy, coeffEnergy]
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, hz, sub_zero]
  exact (h.div_const 2).congr_fun (poly_X_half_succ P)

theorem poly_convolution_le (hP : HasSum (coeffEnergy P.coeff) M)
    (hQ : HasSum (coeffEnergy Q.coeff) N)
    (hs : HasSum (halfEnergy (P * Q).coeff) S) : S ≤ M * N := by
  rw [poly_mul_coeff] at hs
  exact convolution_le hP hQ hs

theorem poly_click_le
    (hP : HasSum (fun j : ℕ => ((j : ℝ) + 1) * coeffEnergy P.coeff j) R)
    (hQ : HasSum (fun j : ℕ => ((j : ℝ) + 1) * coeffEnergy Q.coeff j) T)
    (hd : HasSum (fun j : ℕ => ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j * coeffEnergy P.coeff j) d)
    (he : HasSum (fun j : ℕ => ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j * coeffEnergy Q.coeff j) e)
    (hs : HasSum (halfEnergy ((X * P) * (X * Q)).coeff) S) :
    S + d * e / 2 ≤ R * T := by
  rw [poly_mul_coeff] at hs
  rw [show d * e / 2 = 2 * (d / 2) * (e / 2) by ring]
  exact convolution_le_of_zero (poly_X_energy hP) (poly_X_energy hQ) hs
    (poly_X_half hd) (poly_X_half he) (coeff_X_mul_zero _) (coeff_X_mul_zero _)

end CountingBounds.Paper
end
