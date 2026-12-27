module

public import CountingBounds.Certificate.Moments

@[expose] public section

/-!
# Single-coordinate normalized moments of each test and its heat derivative
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

theorem Family.cont (h : Family f k l) : Continuous k ∧ Continuous l := by
  induction h with
  | atom => exact ⟨basisK_cont _,basisL_cont _⟩
  | add _ _ ih ih' => exact ⟨ih.1.add ih'.1,ih.2.add ih'.2⟩
  | mul a _ ih => exact ⟨continuous_const.mul ih.1,continuous_const.mul ih.2⟩

theorem Family.main (h : Family f k l) (j : ℕ) :
    Mean law (fun x => size x ^ j * k (size x)) ((j.factorial:ℝ)*f j) := by
  induction h with
  | atom hz _ => exact radial_mean hz _
  | add _ _ ih ih' => exact (ih.add ih').congr (fun _ => by ring) (by ring)
  | mul a _ ih => exact (ih.mul a).congr (fun _ => by ring) (by ring)

theorem Family.next (h : Family f k l) (j : ℕ) :
    Mean law (fun x => size x ^ (j+1) * k (size x)) ((j.factorial:ℝ)*((j+1:ℝ)*f (j+1))) := by
  refine (h.main (j+1)).congr (fun _ => rfl) ?_
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem Family.heat (h : Family f k l) (j : ℕ) :
    Mean law (fun x => size x ^ j * l (size x)) ((j.factorial:ℝ)*rise f j) := by
  induction h with
  | @atom z hz hu =>
    have ha := ((Family.atom hz hu).next j).mul ((1/z-1)^2)
    have hb := (radial_mean hz j).mul (1/z-1)
    refine (ha.sub hb).congr (fun x => ?_) ?_
    · unfold basisL
      rw [pow_succ];ring
    · rw [rise_geom z hz];ring
  | add _ _ ih ih' =>
    exact (ih.add ih').congr (fun _ => by ring) (by unfold rise; ring)
  | mul a _ ih =>
    exact (ih.mul a).congr (fun _ => by ring) (by unfold rise; ring)

theorem next_plain (j : ℕ) :
    Mean law (fun x => size x ^ (j+1)) ((j.factorial:ℝ)*(j+1:ℝ)) := by
  refine (plain_mean (j+1)).congr (fun _ => rfl) ?_
  rw [Nat.factorial_succ]
  push_cast
  ring

end CountingBounds.PairTest
end

/-!
# Averaging either the relative phase or the common phase
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

abbrev pairLaw := law.prod law

theorem fixed_spin (z : ℂ) (hz : ‖z‖ = 1) :
    MeasurePreserving (fun x => x*z) law law := by
  have hm := spin_preserves z hz
  refine ⟨hm.measurable,?_⟩
  ext D hD
  let f := D.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hD
  have he (M : Measure ℂ) : M D = ∫⁻ x, f x ∂M := by simp [f,lintegral_indicator_const hD]
  rw [he,he law,lintegral_map hf hm.measurable,law_formula (F := fun a => f (a*z)) (hf.comp hm.measurable),law_formula hf]
  have hi := hm.lintegral_comp (hf.mul (Polar.density_meas 1))
  exact congrArg (ENNReal.ofReal (1/π) * ·)
    (by simpa only [Polar.density,Pi.mul_apply,norm_mul,hz,mul_one] using hi)

def rotate (b : Bool) (θ : ℝ) (p : Point) : Point :=
  (p.1 * (if b then phase θ else 1),p.2 * phase θ)

theorem transform (b : Bool) (θ : ℝ) :
    MeasurePreserving (rotate b θ) pairLaw pairLaw := by
  have hu : ‖(if b then phase θ else (1:ℂ))‖ = 1 := by split <;>simp
  exact (fixed_spin _ hu).prod (fixed_spin _ (phase_unit θ))

theorem turn (b : Bool) {F : Point → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂pairLaw) = ∫⁻ p, ∫⁻ θ, F (rotate b θ p) ∂angleLaw ∂pairLaw := by
  have hm : Measurable (fun p : Point × ℝ => F (rotate b p.2 p.1)) := by
    refine hF.comp ?_
    cases b <;> simp [rotate] <;> fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [show ∀ θ, (∫⁻ p, F (rotate b θ p) ∂pairLaw) = ∫⁻ p, F p ∂pairLaw from
    fun θ => (transform b θ).lintegral_comp hF]
  simp

def invariant (F : Point → ℝ) (b : Bool) := ∀ θ p, F (rotate b θ p) = F p

theorem size_right (b : Bool) (θ : ℝ) (p : Point) : size (rotate b θ p).2 = size p.2 := by
  simp [rotate,size]
theorem size_left (b : Bool) (θ : ℝ) (p : Point) : size (rotate b θ p).1 = size p.1 := by
  cases b <;> simp [rotate,size]

end CountingBounds.PairTest
end

/-!
# Radial tests preserve signed integrals under angular decomposition
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

variable {b : Bool} {F : Form} {G H : Point → ℝ} {a : ℝ}

theorem average_pos (hF : Measurable F) (hG : Measurable G) (hi : invariant G b)
    (hn : ∀ p, 0 ≤ H p)
    (he : ∀ p, (∫⁻ θ, mag (F (rotate b θ p)) ∂angleLaw) = ENNReal.ofReal (H p)) :
    (∫⁻ p, ENNReal.ofReal (G p * size (F p)) ∂pairLaw) =
      ∫⁻ p, ENNReal.ofReal (G p * H p) ∂pairLaw := by
  have hm : Measurable (fun p => ENNReal.ofReal (G p * size (F p))) :=
    (hG.mul (size_meas.comp hF)).ennreal_ofReal
  rw [turn b hm]
  refine lintegral_congr fun p => ?_
  unfold invariant at hi
  simp_rw [hi,ENNReal.ofReal_mul' (size_pos _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul' (hn _)]
  exact congrArg (ENNReal.ofReal (G p) * ·) (he p)

theorem average_real (hF : Measurable F) (hG : Measurable G) (hi : invariant G b)
    (hn : ∀ p, 0 ≤ H p)
    (he : ∀ p, (∫⁻ θ, mag (F (rotate b θ p)) ∂angleLaw) = ENNReal.ofReal (H p))
    (hm : Mean pairLaw (fun p => G p * H p) a) :
    Mean pairLaw (fun p => G p * size (F p)) a := by
  have he' := average_pos (G := fun p => |G p|) (b := b) hF (continuous_abs.measurable.comp hG)
    (fun θ p => congrArg abs (hi θ p)) hn he
  have hi' : Integrable (fun p => G p * size (F p)) pairLaw := by
    refine ⟨(hG.mul (size_meas.comp hF)).aestronglyMeasurable,?_⟩
    have hq := hm.1.hasFiniteIntegral
    unfold HasFiniteIntegral at *
    simp only [Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (hn _)] at hq
    simp only [Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (size_pos _),he']
    exact hq
  refine ⟨hi',?_⟩
  have hh := average_pos (G := fun p => -G p) (b := b) hF hG.neg
    (fun θ p => congrArg Neg.neg (hi θ p)) hn he
  simp only [neg_mul] at hh
  rw [←hm.2,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi',
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hm.1,hh,average_pos hF hG hi hn he]

end CountingBounds.PairTest
end

/-!
# Real moments of an individual monomial with radial payments
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

def mon (n j : ℕ) (p : Point) := size p.1 ^ (n-j) * size p.2 ^ j

theorem mon_nonneg (n j : ℕ) (p : Point) : 0 ≤ mon n j p :=
  mul_nonneg (pow_nonneg (size_pos _) _) (pow_nonneg (size_pos _) _)

def total (p : Point) := size p.1 + size p.2

theorem mon_mean (n j : ℕ) : Mean pairLaw (mon n j) (fac n j) :=
  (plain_mean (n-j)).prod (plain_mean j)

theorem mon_total (h : j ≤ n) :
    Mean pairLaw (fun p => total p * mon n j p) (fac n j * ((n:ℝ)+2)) := by
  have h₁ := (next_plain (n-j)).prod (plain_mean j)
  have h₂ := (plain_mean (n-j)).prod (next_plain j)
  refine (h₁.add h₂).congr (fun p => ?_) ?_
  · unfold total mon
    rw [pow_succ,pow_succ (size p.2)]
    ring
  · rw [fac,Nat.cast_sub h]
    ring

theorem mon_test (h : Family f k l) (n j : ℕ) :
    Mean pairLaw (fun p => k (size p.2) * mon n j p) (fac n j * f j) := by
  refine ((plain_mean (n-j)).prod (h.main j)).congr (fun p => ?_) ?_
  · unfold mon;ring
  · unfold fac;ring

theorem mon_derivative (h : Family f k l) (n j : ℕ) :
    Mean pairLaw (fun p => l (size p.2) * mon n j p) (fac n j * rise f j) := by
  refine ((plain_mean (n-j)).prod (h.heat j)).congr (fun p => ?_) ?_
  · unfold mon;ring
  · unfold fac;ring

theorem mon_spend (h : Family f k l) (hj : j ≤ n) :
    Mean pairLaw (fun p => total p * k (size p.2) * mon n j p) (fac n j * spend f n j) := by
  have h₁ := (next_plain (n-j)).prod (h.main j)
  have h₂ := (plain_mean (n-j)).prod (h.next j)
  refine (h₁.add h₂).congr (fun p => ?_) ?_
  · unfold total mon
    rw [pow_succ,pow_succ (size p.2)]
    ring
  · rw [fac,Nat.cast_sub hj,spend]
    ring

end CountingBounds.PairTest
end

/-!
# Orthogonal expansion of a homogeneous form and summation over the total degree
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

variable {G : Point → ℝ} {b : Bool} {a : ℝ}

def partition (n : ℕ) (x : ℕ → ℂ) (p : Point) :=
  ∑ j ∈ range (n+1), size (x j) * mon n j p

theorem partition_pos (n : ℕ) (x : ℕ → ℂ) (p : Point) : 0 ≤ partition n x p :=
  sum_nonneg fun _ _ => mul_nonneg (size_pos _) (mon_nonneg _ _ _)

theorem circle_moment (n : ℕ) (x : ℕ → ℂ) (p : Point) :
    (∫⁻ θ, mag (hom n x (rotate false θ p)) ∂angleLaw) = ENNReal.ofReal (partition n x p) := by
  have h (θ) : rotate false θ p = (p.1,p.2*phase θ) := by simp [rotate]
  simp_rw [h]
  rw [partial_circle,partition,ENNReal.ofReal_sum_of_nonneg
    (fun j _ => mul_nonneg (size_pos _) (mon_nonneg _ _ _))]
  refine sum_congr rfl fun j _ => ?_
  rw [mon,ENNReal.ofReal_mul (size_pos _),ENNReal.ofReal_mul (pow_nonneg (size_pos _) _),
    ENNReal.ofReal_pow (size_pos _),ENNReal.ofReal_pow (size_pos _),mul_assoc]
  rfl

theorem assemble (x : ℕ → ℂ) (hm : Measurable G) (hr : invariant G false)
    (hv : ∀ j, j ≤ n → Mean pairLaw (fun p => G p * mon n j p) (fac n j * f j)) :
    Mean pairLaw (fun p => G p * size (hom n x p)) (fee n (coeff n x) f) := by
  apply average_real (hom_continuous _ _).measurable hm hr (partition_pos n x) (circle_moment n x)
  have hs (j) (hj : j ∈ range (n+1)) :
      Mean pairLaw (fun p => G p * (size (x j)*mon n j p))
        (f j * ‖coeff n x j‖^2) := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    refine ((hv j hj').mul (size (x j))).congr (fun _ => by ring) ?_
    rw [coeff_norm _ _ _ hj']
    unfold size;ring
  simp only [partition,mul_sum]
  exact Mean.sum (F := fun j p => G p * (size (x j)*mon n j p))
    (A := fun j => f j * ‖coeff n x j‖^2) hs

theorem total_moment {s : Finset ℕ} {v : ℕ → ℝ} {P : ℕ → Form}
    (hp : ∀ n ∈ s, homogeneous n (P n)) (hm : Measurable G) (hr : invariant G true)
    (hv : ∀ n ∈ s, Mean pairLaw (fun p => G p * size (P n p)) (v n)) :
    Mean pairLaw (fun p => G p * size (∑ n ∈ s, P n p)) (∑ n ∈ s, v n) := by
  have hf : Measurable (fun p => ∑ n ∈ s, P n p) :=
    Finset.measurable_fun_sum s (fun n hn => (hp n hn).cont.measurable)
  have he (p : Point) :
      (∫⁻ θ, mag (∑ n ∈ s, P n (rotate true θ p)) ∂angleLaw) =
        ENNReal.ofReal (∑ n ∈ s, size (P n p)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => size_pos _]
    exact total_circle s P hp p
  refine average_real hf hm hr (fun p => sum_nonneg fun i _ => size_pos (P i p)) he ?_
  simp only [mul_sum]
  exact Mean.sum (F := fun n p => G p * size (P n p)) hv

end CountingBounds.PairTest
end

/-!
# Linear combinations and invariance of two-sample integrands
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

open TwoCopy
variable {e a r : ℝ} {F : Form} {G : Point → ℝ}

theorem target_mul (e a r M A U D B J c : ℝ) :
    target e a r M A U D B J * c =
      target e a r (M*c) (A*c) (U*c) (D*c) (B*c) (J*c) := by
  unfold target
  simp only [add_mul,sub_mul,mul_assoc]

theorem Mean.target_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m a' u' d b j : Ω → ℝ} {M A U D B J : ℝ}
    (hm : Mean μ m M) (ha : Mean μ a' A) (hu : Mean μ u' U)
    (hd : Mean μ d D) (hb : Mean μ b B) (hj : Mean μ j J) (e a r : ℝ) :
    Mean μ (fun p => target e a r (m p) (a' p) (u' p) (d p) (b p) (j p))
      (target e a r M A U D B J) :=
  (((((hm.mul (2*r*(r-4/3))).add (((hd.mul a).sub hb).mul r)).add (hu.mul (r^2))).add hj).add
    ((ha.sub (hm.mul (2*r))).mul (r-1/3))).add (ha.mul (defect e a*r))

def strike (p : Point) := (p.1^2 - p.2^2)/2
def price (k : ℝ → ℝ) (p : Point) := k (size p.2)
def bill (k l : ℝ → ℝ) (e a r : ℝ) (p : Point) :=
  target e a r 1 (total p) (price k p) (price l p) (total p * price k p)
    (price k p * size (strike p))

@[fun_prop] theorem total_cont : Continuous total := by unfold total;fun_prop
@[fun_prop] theorem strike_cont : Continuous strike := by unfold strike;fun_prop

theorem total_rotate (b : Bool) : invariant total b := by
  intro θ p
  rw [total,total,size_left,size_right]

theorem price_rotate (k : ℝ → ℝ) (b : Bool) : invariant (price k) b := by
  intro θ p
  rw [price,price,size_right]

theorem strike_rotate (θ : ℝ) (p : Point) :
    size (strike (rotate true θ p)) = size (strike p) := by
  have he : strike (rotate true θ p) = strike p * phase θ ^ 2 := by
    simp only [strike,rotate,↓reduceIte];ring
  rw [he,size,size,norm_mul,norm_pow,phase_unit,one_pow,mul_one]

theorem bill_rotate (k l : ℝ → ℝ) (e a r : ℝ) : invariant (bill k l e a r) true := by
  intro θ p
  rw [bill,bill,total_rotate true θ p,price_rotate k true θ p,price_rotate l true θ p,
    strike_rotate θ p]

theorem bill_cont (h : Family f k l) (e a r : ℝ) : Continuous (bill k l e a r) := by
  obtain ⟨hk,hl⟩ := h.cont
  unfold bill target price
  fun_prop

end CountingBounds.PairTest
end

/-!
# The six moments needed by the corrected trace certificate
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

open TwoCopy

theorem size_mul (x y : ℂ) : size (x*y) = size x * size y := by
  rw [size,size,size,norm_mul,mul_pow]

theorem mean_mass (n : ℕ) (x : ℕ → ℂ) :
    Mean pairLaw (fun p => size (hom n x p)) (mass n (coeff n x)) := by
  have h := assemble (n := n) (f := fun _ => 1) x (G := fun _ => 1)
    measurable_const (fun _ _ => rfl) (fun j _ => by simpa using mon_mean n j)
  simpa only [one_mul,fee,mass] using h

theorem mean_total (n : ℕ) (x : ℕ → ℂ) :
    Mean pairLaw (fun p => total p * size (hom n x p)) (((n:ℝ)+2) * mass n (coeff n x)) := by
  have h := assemble (n := n) (f := fun _ => n+2) x total_cont.measurable
    (total_rotate false) (fun _ hj => mon_total hj)
  simpa only [fee,mass,mul_sum] using h

theorem price_cont {g : ℝ → ℝ} (h : Continuous g) : Continuous (price g) := by
  unfold price;fun_prop

theorem mean_price (h : Family f k l) (n : ℕ) (x : ℕ → ℂ) :
    Mean pairLaw (fun p => price k p * size (hom n x p)) (fee n (coeff n x) f) :=
  assemble x (price_cont h.cont.1).measurable (price_rotate k false)
    (fun j _ => mon_test h n j)

theorem mean_heat (h : Family f k l) (n : ℕ) (x : ℕ → ℂ) :
    Mean pairLaw (fun p => price l p * size (hom n x p)) (fee n (coeff n x) (rise f)) :=
  assemble x (price_cont h.cont.2).measurable (price_rotate l false)
    (fun j _ => mon_derivative h n j)

theorem mean_loss (h : Family f k l) (n : ℕ) (x : ℕ → ℂ) :
    Mean pairLaw (fun p => total p * price k p * size (hom n x p))
      (fee n (coeff n x) (spend f n)) :=
  assemble x (total_cont.measurable.mul (price_cont h.cont.1).measurable)
    (fun θ p => congrArg₂ (· * ·) (total_rotate false θ p) (price_rotate k false θ p))
    (fun _ hj => mon_spend h hj)

theorem mean_click (h : Family f k l) (n : ℕ) (x : ℕ → ℂ) :
    Mean pairLaw (fun p => price k p * size (strike p) * size (hom n x p))
      (fee (n+2) (click n (coeff n x)) f) := by
  refine (mean_price h (n+2) (rawHit n x)).congr (fun p => ?_) (fee_hit _ _ _)
  rw [hit_eval,size_mul,strike,mul_assoc]

theorem mean_bill (h : Family f k l) (e a r : ℝ) (n : ℕ) (x : ℕ → ℂ) :
    Mean pairLaw (fun p => bill k l e a r p * size (hom n x p))
      (target e a r (mass n (coeff n x)) (((n:ℝ)+2) * mass n (coeff n x))
        (fee n (coeff n x) f) (fee n (coeff n x) (rise f)) (fee n (coeff n x) (spend f n))
        (fee (n+2) (click n (coeff n x)) f)) := by
  refine ((mean_mass n x).target_eq (mean_total n x) (mean_price h n x) (mean_heat h n x)
    (mean_loss h n x) (mean_click h n x) e a r).congr (fun p => ?_) rfl
  rw [bill,target_mul,one_mul]

end CountingBounds.PairTest
end

/-!
# Reduction of each signed polynomial test to the finite-dimensional certificate
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

open TwoCopy
variable {G : Point → ℝ} {P : Form} {e a r : ℝ}

def Good (G : Point → ℝ) :=
  Continuous G ∧ invariant G true ∧ ∀ n x,
    ∃ v, Mean pairLaw (fun p => G p * size (hom n x p)) v ∧ 0 ≤ v

theorem Good.full (h : Good G) (hp : decomposes P) :
    0 ≤ ∫ p, G p * size (P p) ∂pairLaw := by
  obtain ⟨s,P',hs,he⟩ := hp
  have hv (i : ℕ) (hi : i ∈ s) :
      ∃ v, Mean pairLaw (fun p => G p * size (P' i p)) v ∧ 0 ≤ v := by
    obtain ⟨x,hx⟩ := hs i hi
    rw [hx]
    exact h.2.2 _ _
  choose! v hv using hv
  simp_rw [he]
  rw [(total_moment (v := v) hs h.1.measurable h.2.1 (fun i hi => (hv i hi).1)).2]
  exact sum_nonneg fun i hi => (hv i hi).2

theorem good_energy : Good (fun p => total p - 2) := by
  refine ⟨by fun_prop,fun θ p => congrArg (· - 2) (total_rotate true θ p),fun n x => ?_⟩
  refine ⟨_,((mean_total n x).sub ((mean_mass n x).mul 2)).congr
    (fun p => (sub_mul _ _ _).symm) rfl,?_⟩
  rw [add_mul,add_sub_cancel_right]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

theorem good_price (h : Family f k l) (hc : close e f) : Good (price k) :=
  ⟨price_cont h.cont.1,price_rotate _ _,fun n x =>
    ⟨_,mean_price h n x,(fee_range n _ hc).1⟩⟩

theorem good_cap (h : Family f k l) (hc : close e f) :
    Good (fun p => 1551/1000+e - price k p) := by
  refine ⟨continuous_const.sub (price_cont h.cont.1),
    fun θ p => congrArg (_ - ·) (price_rotate k true θ p),fun n x => ?_⟩
  refine ⟨_,(((mean_mass n x).mul (1551/1000+e)).sub (mean_price h n x)).congr
    (fun p => (sub_mul _ _ _).symm) rfl,sub_nonneg.mpr (fee_range n _ hc).2⟩

theorem good_bill (h : Family f k l) (hc : close e f) (he : 0 ≤ e) (hu : e ≤ 1/4)
    (ha : 1 ≤ a) (hr : 1 ≤ r) : Good (bill k l e a r) := by
  refine ⟨bill_cont h e a r,bill_rotate k l e a r,fun n x => ?_⟩
  exact ⟨_,mean_bill h e a r n x,certificate hc he hu ha hr n (coeff n x)
    (fun _ hj => by rw [coeff,ite_eq_right (not_le.mpr hj)])⟩

end CountingBounds.PairTest
end

/-!
# The center and difference coordinates preserve pairVol and the two quadratic statistics
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

def root : ℂ := ((√(1/2 : ℝ) : ℝ) : ℂ)
theorem root_sq : root ^ 2 = 1/2 := by
  unfold root
  rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem root_size : size root = 1/2 := by
  rw [size,←norm_pow,root_sq]
  norm_num

def mix (p : Point) : Point :=
  (lin root root p,lin root (-root) p)

@[fun_prop] theorem mix_cont : Continuous mix := by unfold mix lin;fun_prop

theorem mix_eq (p : Point) : mix p = (root*(p.1+p.2),root*(p.1-p.2)) := by
  simp [mix,lin,mul_add,sub_eq_add_neg]

@[simp] theorem mix_mix (p : Point) : mix (mix p) = p := by
  simp only [mix_eq]
  ext1
  · linear_combination 2*p.1*root_sq
  · linear_combination 2*p.2*root_sq

theorem mix_total (p : Point) : total (mix p) = total p := by
  rw [mix_eq,total,total]
  dsimp only
  rw [size_mul,size_mul,root_size,←mul_add]
  unfold size
  rw [parallelogram_law_with_norm ℝ]
  ring

theorem mix_strike (p : Point) : strike (mix p) = p.1*p.2 := by
  rw [strike,mix_eq]
  dsimp only
  rw [mul_pow,mul_pow,root_sq]
  ring

abbrev pairVol := (volume : Measure ℂ).prod (volume : Measure ℂ)

theorem shear (a : ℂ) :
    MeasurePreserving (fun p : Point => (p.1,a*p.1+p.2)) pairVol pairVol :=
  (MeasurePreserving.id (volume : Measure ℂ)).skew_product (g := fun x y => a*x+y)
    (by unfold Function.uncurry;fun_prop)
    (ae_of_all _ fun x => (measurePreserving_add_left volume (a*x)).map_eq)

theorem shear_left (a : ℂ) :
    MeasurePreserving (fun p : Point => (a*p.2+p.1,p.2)) pairVol pairVol :=
  Measure.measurePreserving_swap.comp ((shear a).comp Measure.measurePreserving_swap)

theorem mix_pairVol : MeasurePreserving mix pairVol pairVol := by
  let t := 1-2*root
  have h := ((shear (-t)).comp ((MeasurePreserving.id (volume : Measure ℂ)).prod
    (spin_preserves (-1) (by simp)))).comp ((shear_left root).comp (shear t))
  convert h using 1
  funext p
  rw [mix_eq]
  dsimp [t]
  ext1
  · linear_combination 2*p.1*root_sq
  · linear_combination ((4*root-4)*p.1-2*p.2)*root_sq

end CountingBounds.PairTest
end

/-!
# Product-polynomial lower bounds in the original two signal coordinates
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

def pdf (z : ℂ) := ENNReal.ofReal (1/π) * Polar.density 1 z
@[fun_prop] theorem pdf_meas : Measurable pdf := by unfold pdf;fun_prop

theorem law_density : law = volume.withDensity pdf := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [law_formula hφ,lintegral_withDensity_eq_lintegral_mul _ pdf_meas hφ,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x => by simp only [Pi.mul_apply,pdf];ac_rfl

def both (p : Point) := pdf p.1 * pdf p.2
@[fun_prop] theorem both_meas : Measurable both := by unfold both;fun_prop

theorem pdf_mix (p : Point) : both (mix p) = both p := by
  unfold both pdf Polar.density
  rw [mul_mul_mul_comm,mul_mul_mul_comm (ENNReal.ofReal _) (ex _) _ (ex _),←ex_add,←ex_add]
  congr 2
  have h := mix_total p
  unfold total size at h
  linarith

theorem mix_law : MeasurePreserving mix pairLaw pairLaw := by
  have hd : pairLaw = pairVol.withDensity both := by
    rw [pairLaw,law_density,prod_withDensity pdf_meas pdf_meas];rfl
  refine ⟨mix_cont.measurable,Measure.ext_of_lintegral _ fun φ hφ => ?_⟩
  rw [lintegral_map hφ mix_cont.measurable,hd,
    lintegral_withDensity_eq_lintegral_mul _ both_meas (g := fun x => φ (mix x)) (hφ.comp mix_cont.measurable),
    lintegral_withDensity_eq_lintegral_mul _ both_meas hφ]
  simpa only [Pi.mul_apply,Function.comp_apply,pdf_mix] using
    mix_pairVol.lintegral_comp (both_meas.mul hφ)

theorem mix_embed : MeasurableEmbedding mix :=
  mix_cont.measurable.measurableEmbedding (Function.Involutive.injective mix_mix)

theorem Good.separate {G : Point → ℝ} (hg : Good G) (P Q : Polynomial ℂ) :
    0 ≤ ∫ p, G (mix p) * (size (P.eval p.1) * size (Q.eval p.2)) ∂pairLaw := by
  rw [←mix_law.integral_comp mix_embed]
  simp only [mix_mix,←size_mul]
  exact hg.full (decomposes.product P Q root root root (-root))

end CountingBounds.PairTest
end
