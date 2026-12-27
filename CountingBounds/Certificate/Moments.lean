module

public import CountingBounds.Certificate.Weights
public import Mathlib.MeasureTheory.Integral.Prod
public import CountingBounds.Model.Likelihood

@[expose] public section

/-!
# Finite linear combinations of radial Gaussian test kernels
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open TwoCopy
variable {f g : ℕ → ℝ} {k l : ℝ → ℝ} {e : ℝ}

/-- Radial kernel and its planar heat generator. -/
def basisK (z x : ℝ) : ℝ := (1/z) * Real.exp (- (1/z - 1)*x)
def basisL (z x : ℝ) : ℝ := ((1/z-1)^2*x - (1/z-1)) * basisK z x

/-- The same finite linear combination is used in all three components. -/
inductive Family : (ℕ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | atom {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) :
    Family (fun n => z^n) (basisK z) (basisL z)
  | add {f g : ℕ → ℝ} {k l p q : ℝ → ℝ} (hf : Family f k l) (hg : Family g p q) :
    Family (fun n => f n + g n) (fun x => k x + p x) (fun x => l x + q x)
  | mul (a : ℝ) {f : ℕ → ℝ} {k l : ℝ → ℝ} (hf : Family f k l) :
    Family (fun n => a*f n) (fun x => a*k x) (fun x => a*l x)

def available (f : ℕ → ℝ) := ∃ k l, Family f k l

theorem available.add (hf : available f) (hg : available g) :
    available (fun n => f n + g n) := by
  obtain ⟨_,_,hf⟩ := hf
  obtain ⟨_,_,hg⟩ := hg
  exact ⟨_,_,hf.add hg⟩

theorem available.mul (hf : available f) (a : ℝ) : available (fun n => a*f n) := by
  obtain ⟨_,_,hf⟩ := hf
  exact ⟨_,_,hf.mul a⟩

theorem available_const (a : ℝ) : available (fun _ => a) := by
  have h : available (fun n => (1:ℝ)^n) := ⟨_,_,Family.atom one_pos le_rfl⟩
  simpa using h.mul a

def approx (f : ℕ → ℝ) := ∀ δ : ℝ, 0 < δ → ∃ g, available g ∧ ∀ n, |g n - f n| ≤ δ

theorem available.dense (h : available f) : approx f :=
  fun _ hδ => ⟨_,h,fun _ => by simpa using hδ.le⟩

theorem approx.add (hf : approx f) (hg : approx g) :
    approx (fun n => f n + g n) := by
  intro δ hδ
  obtain ⟨f',ha,ha'⟩ := hf (δ/2) (by positivity)
  obtain ⟨g',hb,hb'⟩ := hg (δ/2) (by positivity)
  refine ⟨_,ha.add hb,fun n => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith [ha' n,hb' n])

theorem approx.mul (hf : approx f) (a : ℝ) : approx (fun n => a*f n) := by
  intro δ hδ
  obtain ⟨g,hg,hg'⟩ := hf (δ/(|a|+1)) (by positivity)
  refine ⟨_,hg.mul a,fun n => ?_⟩
  rw [←mul_sub,abs_mul]
  have h := (le_div_iff₀' (by positivity : 0 < |a|+1)).mp (hg' n)
  linarith [abs_nonneg (g n - f n)]

theorem approx.sum (F : ℕ → ℕ → ℝ) (s : Finset ℕ) (h : ∀ i ∈ s, approx (F i)) :
    approx (fun n => ∑ i ∈ s, F i n) := by
  induction s using Finset.induction_on with
  | empty => simpa using (available_const 0).dense
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

end CountingBounds.PairTest
end

/-!
# Elementary operations on integrable real-valued tests
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {f g : Ω → ℝ} {a b : ℝ}

/-- Signed scalar integrals are always accompanied by their integrability. -/
def Mean (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop :=
  Integrable f μ ∧ ∫ x, f x ∂μ = a

theorem Mean.add (hf : Mean μ f a) (hg : Mean μ g b) :
    Mean μ (fun x => f x + g x) (a+b) :=
  ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

theorem Mean.sub (hf : Mean μ f a) (hg : Mean μ g b) :
    Mean μ (fun x => f x - g x) (a-b) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

theorem Mean.mul (hf : Mean μ f a) (c : ℝ) :
    Mean μ (fun x => c*f x) (c*a) :=
  ⟨hf.1.const_mul _,by rw [integral_const_mul,hf.2]⟩

theorem Mean.congr (hf : Mean μ f a) (h : ∀ x, f x = g x) (he : a = b) : Mean μ g b := by
  rw [←funext h,←he]
  exact hf

theorem Mean.sum {ι : Type*} {s : Finset ι} {F : ι → Ω → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, Mean μ (F i) (A i)) :
    Mean μ (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, A i) := by
  have hi (i) (h' : i ∈ s) := (h i h').1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i hi' => (h i hi').2

theorem Mean.prod [SFinite μ] [SFinite ν] {h : Ω' → ℝ}
    (hf : Mean μ f a) (hh : Mean ν h b) :
    Mean (μ.prod ν) (fun p => f p.1 * h p.2) (a*b) :=
  ⟨hf.1.mul_prod hh.1,by rw [integral_prod_mul,hf.2,hh.2]⟩

theorem Mean.of_nonneg (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (ha : 0 ≤ a)
    (he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal a) :
    Mean μ f a := by
  have hi : Integrable f μ :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr
      (he.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hi.aestronglyMeasurable,
    he,ENNReal.toReal_ofReal ha]

end CountingBounds.PairTest
end

/-!
# One-sided uniform approximation of a finitely supported radial price
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open TwoCopy
variable {f g : ℕ → ℝ} {k l : ℝ → ℝ} {e : ℝ}

def pulse (j n : ℕ) : ℝ := if n = j then 1 else 0

theorem pulse_sum (f : ℕ → ℝ) (j n : ℕ) :
    (∑ i ∈ Finset.range j, f i * pulse i n) = if n < j then f n else 0 := by
  simp [pulse,Finset.sum_ite_eq]

theorem pulse_approx (j : ℕ) : approx (pulse j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro δ hδ
    let z := min (δ/2) 1
    have hz : 0 < z := lt_min (by positivity) one_pos
    have hu : z ≤ 1 := min_le_right _ _
    have hd : z ≤ δ/2 := min_le_left _ _
    have hs : approx (fun n => ∑ i ∈ Finset.range j, z^i * pulse i n) :=
      approx.sum (fun i n => z^i * pulse i n) _ fun i hi =>
        (ih i (Finset.mem_range.mp hi)).mul _
    have hp : available (fun n => z^n) := ⟨_,_,Family.atom hz hu⟩
    let F := fun n : ℕ => (z^j)⁻¹ * (z^n + (-1) *
      ∑ i ∈ Finset.range j, z^i * pulse i n)
    have hf : approx F := (hp.dense.add (hs.mul (-1))).mul _
    obtain ⟨g,hg,hg'⟩ := hf (δ/2) (by positivity)
    refine ⟨g,hg,fun n => ?_⟩
    have he : |F n - pulse j n| ≤ δ/2 := by
      unfold F
      rw [pulse_sum (fun i => z^i),pulse]
      rcases lt_trichotomy n j with h|h|h
      · simp [h,h.ne]
        positivity
      · subst n
        simp [(pow_ne_zero j hz.ne')]
        positivity
      · simp only [h.not_gt,h.ne',↓reduceIte,mul_zero,add_zero,sub_zero]
        rw [abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
        refine le_trans (pow_le_pow_of_le_one hz.le hu (show j+1 ≤ n from h)) ?_
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left hd (by positivity)
    exact (abs_sub_le (g n) (F n) (pulse j n)).trans (by linarith [hg' n,he])

theorem finite_approx (f : ℕ → ℝ) (m : ℕ) (h : ∀ j, m ≤ j → f j = 0) :
    approx f := by
  have he : f = fun n => ∑ i ∈ Finset.range m, f i * pulse i n := by
    funext n
    rw [pulse_sum]
    split
    · rfl
    · exact h n (by omega)
  rw [he]
  exact approx.sum (fun i n => f i * pulse i n) _ fun i _ => (pulse_approx i).mul _

def close (e : ℝ) (f : ℕ → ℝ) := ∀ j, u j ≤ f j ∧ f j ≤ u j + e

theorem choose (he : 0 < e) : ∃ f k l, Family f k l ∧ close e f := by
  have h : approx u := finite_approx u 11 fun j hj => by
    rw [u,weight_zero j hj]
    simp
  obtain ⟨g,hg,hg'⟩ := h (e/2) (by positivity)
  obtain ⟨k,l,hh⟩ := hg.add (available_const (e/2))
  refine ⟨_,k,l,hh,fun j => ?_⟩
  have hj := abs_le.mp (hg' j)
  constructor <;> linarith

end CountingBounds.PairTest
end

/-!
# Heat and intensity weights in one total-degree block
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open TwoCopy
variable {f g : ℕ → ℝ} {k l : ℝ → ℝ} {e : ℝ}

def rise (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j:ℝ)+1)*f (j+1) - (2*j+1)*f j + j*f (j-1)

def spend (f : ℕ → ℝ) (n j : ℕ) : ℝ :=
  ((n:ℝ) - j + 1)*f j + (j+1:ℝ)*f (j+1)

def defect (e a : ℝ) := 2*e+4*(a-1)

theorem close.positive (h : close e f) (j : ℕ) : 0 ≤ f j := (u_nonneg j).trans (h j).1

theorem close.bounded (h : close e f) (he : e ≤ 1/4) (j : ℕ) : f j ≤ 2 := by
  linarith [(h j).2,u_bound j]

theorem close.rise_min (h : close e f) (he : e ≤ 1/4) {n j : ℕ} (hj : j ≤ n) :
    -(4*((n:ℝ)+2)) ≤ rise f j := by
  have hx := (Nat.cast_le (α := ℝ)).mpr hj
  have hy := mul_le_mul_of_nonneg_left (h.bounded he j)
    (show 0 ≤ 2*(j:ℝ)+1 by positivity)
  unfold rise
  linarith [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (h.positive (j+1)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (h.positive (j-1)),Nat.cast_nonneg (α := ℝ) n]

theorem close.compare (h : close e f) (he : 0 ≤ e) (he' : e ≤ 1/4) {a : ℝ} (ha : 1 ≤ a)
    {n j : ℕ} (hj : j ≤ n) :
    silentDiag n j ≤ a * rise f j - spend f n j + defect e a * ((n:ℝ)+2) := by
  have hi := mul_le_mul_of_nonneg_left (h.rise_min he' hj) (sub_nonneg.mpr ha)
  have ht := mul_le_mul_of_nonneg_left (h j).2
    (show 0 ≤ (n:ℝ)+j+2 by positivity)
  have hu := mul_le_mul_of_nonneg_left (h (j-1)).1 (Nat.cast_nonneg (α := ℝ) j)
  have hw := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hj) he
  have hb : silentDiag n j ≤ rise f j - spend f n j + 2*e*((n:ℝ)+2) := by
    unfold silentDiag rise spend
    linarith
  unfold defect
  linarith

theorem rise_geom (z : ℝ) (hz : 0 < z) (j : ℕ) :
    rise (fun i => z^i) j = (1/z - 1)^2 * (((j:ℝ)+1)*z^(j+1)) - (1/z - 1)*z^j := by
  cases j with
  | zero => simp [rise]; field_simp;ring
  | succ j =>
    simp only [rise,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    ring

end CountingBounds.PairTest
end

/-!
# The exact integer certificate tolerates a one-sided kernel error and a scale correction
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open TwoCopy
variable {f g : ℕ → ℝ} {k l : ℝ → ℝ} {e : ℝ}

open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fee (n : ℕ) (x : ℕ → E) (f : ℕ → ℝ) :=
  ∑ j ∈ range (n+1), f j * ‖x j‖^2

omit [InnerProductSpace ℝ E] in
theorem fee_le (n : ℕ) (x : ℕ → E)
    (h : ∀ j, j ≤ n → f j ≤ g j) : fee n x f ≤ fee n x g :=
  sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (h j (Nat.le_of_lt_succ (mem_range.mp hj)))
    (sq_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem fee_range (n : ℕ) (x : ℕ → E) (h : close e f) :
    0 ≤ fee n x f ∧ fee n x f ≤ (1551/1000+e) * mass n x := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (h.positive j) (sq_nonneg _)
  unfold mass
  rw [mul_sum]
  exact fee_le (g := fun _ => 1551/1000+e) n x fun j _ =>
    (h j).2.trans (add_le_add (u_bound j) le_rfl)

omit [InnerProductSpace ℝ E] in
theorem drift_compare (n : ℕ) (x : ℕ → E) (h : close e f) (he : 0 ≤ e) (hu : e ≤ 1/4)
    {a : ℝ} (ha : 1 ≤ a) :
    silent n x ≤ a * fee n x (rise f) - fee n x (spend f n) +
      defect e a * (((n:ℝ)+2) * mass n x) := by
  simp only [silent,fee,mass,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  exact sum_le_sum fun j hj => by
    simp only [←mul_assoc,←sub_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (h.compare he hu ha (Nat.le_of_lt_succ (mem_range.mp hj)))
      (sq_nonneg _)

def target (e a r M A U D B J : ℝ) :=
  2*r*(r-4/3)*M + r*(a*D-B) + r^2*U + J + (r-1/3)*(A-2*r*M) + defect e a*r*A

theorem certificate (h : close e f) (he : 0 ≤ e) (hu : e ≤ 1/4) {a r : ℝ}
    (ha : 1 ≤ a) (hr : 1 ≤ r) (n : ℕ) (x : ℕ → E) (hz : ∀ j, n < j → x j = 0) :
    0 ≤ target e a r (mass n x) (((n:ℝ)+2) * mass n x) (fee n x f)
      (fee n x (rise f)) (fee n x (spend f n)) (fee (n+2) (click n x) f) := by
  have h₀ := correctedTrace r hr n x hz
  have h₁ := mul_le_mul_of_nonneg_left (drift_compare n x h he hu ha) (show 0 ≤ r by linarith)
  have h₂ := mul_le_mul_of_nonneg_left
    (fee_le (f := u) (g := f) n x (fun j _ => (h j).1)) (sq_nonneg r)
  have h₃ := fee_le (f := u) (g := f) (n+2) (click n x) (fun j _ => (h j).1)
  unfold weightSum at h₀
  unfold target
  unfold fee at *
  linarith only [h₀,h₁,h₂,h₃]

end CountingBounds.PairTest
end

/-!
# Two-variable homogeneous polynomials in the sum and difference coordinates
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open TwoCopy Finset
abbrev Point := ℂ × ℂ
abbrev Form := Point → ℂ
variable {f g : Form} {n j : ℕ}

/-- Plain polynomial coefficients. The factorial factors are attached only in the norm. -/
def hom (n : ℕ) (x : ℕ → ℂ) (p : Point) :=
  ∑ j ∈ range (n+1), x j * p.1^(n-j) * p.2^j

def homogeneous (n : ℕ) (F : Form) := ∃ x, F = hom n x

theorem homogeneous.zero (n : ℕ) : homogeneous n (fun _ => 0) :=
  ⟨fun _ => 0,by funext; simp [hom]⟩

theorem homogeneous.constant (z : ℂ) : homogeneous 0 (fun _ => z) :=
  ⟨fun _ => z,by funext; simp [hom]⟩

theorem homogeneous.add (hf : homogeneous n f) (hg : homogeneous n g) :
    homogeneous n (fun p => f p + g p) := by
  obtain ⟨x,rfl⟩ := hf
  obtain ⟨y,rfl⟩ := hg
  exact ⟨fun j => x j + y j,by funext; simp [hom,add_mul,sum_add_distrib]⟩

theorem homogeneous.mul (hf : homogeneous n f) (z : ℂ) :
    homogeneous n (fun p => z * f p) := by
  obtain ⟨x,rfl⟩ := hf
  exact ⟨fun j => z * x j,by funext; simp only [hom,mul_sum,mul_assoc]⟩

def leftUp (n : ℕ) (x : ℕ → ℂ) (j : ℕ) := if j ≤ n then x j else 0
def rightUp (x : ℕ → ℂ) (j : ℕ) := if j = 0 then 0 else x (j-1)

theorem up₁ (n : ℕ) (x : ℕ → ℂ) (p : Point) :
    hom (n+1) (leftUp n x) p = p.1 * hom n x p := by
  rw [hom,sum_range_succ,hom,mul_sum,show leftUp n x (n+1) = 0 by simp [leftUp],
    zero_mul,zero_mul,add_zero]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [leftUp,ite_eq_left h,show n+1-j = (n-j)+1 by omega,pow_succ]
  ring

theorem up₂ (n : ℕ) (x : ℕ → ℂ) (p : Point) :
    hom (n+1) (rightUp x) p = p.2 * hom n x p := by
  rw [hom,sum_range_succ',hom,mul_sum,show rightUp x 0 = 0 by simp [rightUp],
    zero_mul,zero_mul,add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [rightUp,ite_eq_right (by omega),Nat.add_sub_cancel,Nat.add_sub_add_right,pow_succ]
  ring

theorem homogeneous.left (hf : homogeneous n f) : homogeneous (n+1) (fun p => p.1 * f p) := by
  obtain ⟨x,rfl⟩ := hf
  exact ⟨_,funext fun p => (up₁ n x p).symm⟩

theorem homogeneous.right (hf : homogeneous n f) : homogeneous (n+1) (fun p => p.2 * f p) := by
  obtain ⟨x,rfl⟩ := hf
  exact ⟨_,funext fun p => (up₂ n x p).symm⟩

theorem simultaneous (n : ℕ) (x : ℕ → ℂ) (p : Point) (w : ℂ) :
    hom n x (p.1*w,p.2*w) = hom n x p * w^n := by
  rw [hom,hom,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [mul_pow]
  conv_rhs => rhs; rw [←Nat.sub_add_cancel h,pow_add]
  ring

@[fun_prop] theorem hom_continuous (n : ℕ) (x : ℕ → ℂ) : Continuous (hom n x) := by
  unfold hom;fun_prop

theorem homogeneous.cont (hf : homogeneous n f) : Continuous f := by
  obtain ⟨x,rfl⟩ := hf
  exact hom_continuous n x

end CountingBounds.PairTest
end

/-!
# Factorial normalization and the unnormalized double click
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open TwoCopy Finset
variable {f g : Form} {n j : ℕ}

def fac (n j : ℕ) := ((n-j).factorial:ℝ)*j.factorial
def coeff (n : ℕ) (x : ℕ → ℂ) (j : ℕ) :=
  if j ≤ n then √(fac n j) • x j else 0

theorem fac_pos (n j : ℕ) : 0 < fac n j := by
  unfold fac
  exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

theorem coeff_norm (n : ℕ) (x : ℕ → ℂ) (j : ℕ) (h : j ≤ n) :
    ‖coeff n x j‖^2 = fac n j * ‖x j‖^2 := by
  rw [coeff,ite_eq_left h,norm_root _ (fac_pos n j).le]

theorem fac_left (hj : j ≤ n) : fac (n+2) j = plusSq n j * fac n j := by
  rw [fac,fac,show n+2-j = n-j+2 by omega,Nat.factorial_succ,Nat.factorial_succ,plusSq]
  push_cast [Nat.cast_sub hj]
  ring

theorem fac_right (n j : ℕ) : fac (n+2) (j+2) = minusSq (j+2) * fac n j := by
  rw [fac,fac,Nat.add_sub_add_right,Nat.factorial_succ,Nat.factorial_succ,minusSq]
  push_cast
  ring

def rawHit (n : ℕ) (x : ℕ → ℂ) (j : ℕ) :=
  (1/2:ℝ) • (leftUp (n+1) (leftUp n x) j - rightUp (rightUp x) j)

theorem hit_eval (n : ℕ) (x : ℕ → ℂ) (p : Point) :
    hom (n+2) (rawHit n x) p = ((p.1^2-p.2^2)/2) * hom n x p := by
  have h : hom (n+2) (rawHit n x) p = (1/2:ℝ) •
      (hom (n+2) (leftUp (n+1) (leftUp n x)) p - hom (n+2) (rightUp (rightUp x)) p) := by
    simp only [hom,rawHit,←sum_sub_distrib,Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [sub_mul,smul_mul_assoc]
  rw [h,up₁,up₁,up₂,up₂,Complex.real_smul]
  push_cast
  ring

end CountingBounds.PairTest
end

/-!
# Finite decomposition of a polynomial product after orthogonal mixing
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open TwoCopy Finset Polynomial
variable {f g : Form} {n j : ℕ}

def decomposes (f : Form) := ∃ (s : Finset ℕ) (a : ℕ → Form),
  (∀ n ∈ s, homogeneous n (a n)) ∧ (∀ p, f p = ∑ n ∈ s, a n p)

theorem homogeneous.single (h : homogeneous n f) : decomposes f := by
  refine ⟨{n},fun _ => f,?_,fun p => by simp⟩
  intro j hj
  rwa [mem_singleton.mp hj]

theorem sum_fill (s t : Finset ℕ) (h : s ⊆ t) (a : ℕ → Form) (p : Point) :
    ∑ n ∈ t, (if n ∈ s then a n p else 0) = ∑ n ∈ s, a n p := by
  rw [←sum_filter]
  congr 1
  ext
  simp only [mem_filter]
  exact and_iff_right_of_imp fun h' => h h'

theorem decomposes.add (hf : decomposes f) (hg : decomposes g) :
    decomposes (fun p => f p + g p) := by
  obtain ⟨s,a,ha,ea⟩ := hf
  obtain ⟨t,b,hb,eb⟩ := hg
  refine ⟨s ∪ t,fun n p => (if n ∈ s then a n p else 0) + (if n ∈ t then b n p else 0),
    fun n _ => homogeneous.add ?_ ?_,?_⟩
  · by_cases h : n ∈ s
    · simpa only [h,↓reduceIte] using ha n h
    · simpa only [h,↓reduceIte] using homogeneous.zero n
  · by_cases h : n ∈ t
    · simpa only [h,↓reduceIte] using hb n h
    · simpa only [h,↓reduceIte] using homogeneous.zero n
  intro p
  dsimp only
  rw [ea p,eb p,sum_add_distrib,sum_fill s _ subset_union_left,sum_fill t _ subset_union_right]

def lin (b c : ℂ) (p : Point) := b * p.1 + c * p.2

theorem homogeneous.extend (hf : homogeneous n f) (b c : ℂ) :
    homogeneous (n+1) (fun p => lin b c p * f p) := by
  simpa only [lin,add_mul,mul_assoc] using (hf.left.mul b).add (hf.right.mul c)

theorem homogeneous.power (hf : homogeneous n f) (b c : ℂ) (j : ℕ) :
    homogeneous (n+j) (fun p => (lin b c p)^j * f p) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => simpa only [pow_succ',mul_assoc,Nat.add_assoc] using ih.extend b c

theorem decomposes.product (P Q : Polynomial ℂ) (b c d e : ℂ) :
    decomposes (fun p => P.eval (lin b c p) * Q.eval (lin d e p)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [eval_add,add_mul]
    exact hP.add hQ
  | monomial n x =>
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [eval_add,mul_add]
      exact hP.add hQ
    | monomial m y =>
      simp only [eval_monomial]
      have h := (((homogeneous.constant (x*y)).power d e m).power b c n).single
      convert h using 1
      funext p
      ring

end CountingBounds.PairTest
end

/-!
# The physical double update acts by the certified two-step coefficient rule
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open TwoCopy Finset
variable {f g : Form} {n j : ℕ}

theorem plus_part (n j : ℕ) (x : ℕ → ℂ) :
    √(fac (n+2) j) • leftUp (n+1) (leftUp n x) j = √(plusSq n j) • coeff n x j := by
  by_cases h : j ≤ n
  · rw [leftUp,ite_eq_left (by omega),leftUp,ite_eq_left h,coeff,ite_eq_left h,
      fac_left h,Real.sqrt_mul' _ (fac_pos _ _).le,mul_smul]
  simp only [leftUp,h,↓reduceIte,coeff,smul_zero,ite_self]

theorem minus_part (n j : ℕ) (x : ℕ → ℂ) (hj : j ≤ n+2) :
    √(fac (n+2) j) • rightUp (rightUp x) j = √(minusSq j) • coeff n x (j-2) := by
  match j with
  | 0 => simp [rightUp,minusSq]
  | 1 => simp [rightUp,minusSq]
  | j+2 =>
    rw [rightUp,ite_eq_right (by omega),show j+2-1 = j+1 by omega,rightUp,
      ite_eq_right (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel,fac_right]
    rw [Real.sqrt_mul' _ (fac_pos _ _).le,mul_smul,coeff,ite_eq_left (by omega)]

theorem coeff_hit (n : ℕ) (x : ℕ → ℂ) {j : ℕ} (hj : j ≤ n+2) :
    coeff (n+2) (rawHit n x) j = click n (coeff n x) j := by
  rw [coeff,ite_eq_left hj,rawHit,smul_comm (√(fac _ _)) (1/2:ℝ),
    smul_sub,plus_part,minus_part n j x hj,click]

theorem fee_hit (n : ℕ) (x : ℕ → ℂ) (v : ℕ → ℝ) :
    fee (n+2) (coeff (n+2) (rawHit n x)) v = fee (n+2) (click n (coeff n x)) v := by
  exact sum_congr rfl fun j hj => by rw [coeff_hit n x (Nat.le_of_lt_succ (mem_range.mp hj))]

end CountingBounds.PairTest
end

/-!
# Separate the different total degrees and then the relative degrees
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open TwoCopy Finset Polynomial
variable {f g : Form} {n j : ℕ}

open Polar

theorem circular (s : Finset ℕ) (a : ℕ → ℂ) :
    (∫⁻ θ, mag (∑ n ∈ s, a n * phase θ ^ n) ∂angleLaw) = ∑ n ∈ s, mag (a n) := by
  let p := ∑ n ∈ s, Polynomial.monomial n (a n)
  have he (w : ℂ) : p.eval w = ∑ n ∈ s, a n * w^n := by
    simp [p,eval_finsetSum,eval_monomial]
  have hc (n : ℕ) : p.coeff n = if n ∈ s then a n else 0 := by
    simp only [p,finsetSum_coeff,coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq']
  have hs : p.support ⊆ s := by
    intro i hi
    by_contra h
    exact mem_support_iff.mp hi (by rw [hc,ite_eq_right h])
  have hz : mag (1:ℂ) = 1 := by simp [mag]
  have h := mode_sum p 1
  simp only [one_mul,hz,one_pow,mul_one] at h
  rw [Finset.sum_subset hs (fun i _ hi => by
    simp [notMem_support_iff.mp hi,mag])] at h
  simp_rw [he] at h
  refine h.trans (sum_congr rfl ?_)
  intro j hj
  rw [hc,ite_eq_left hj]

theorem homo_rotate {j : ℕ} (h : homogeneous j f) (p : Point) (z : ℂ) :
    f (p.1*z,p.2*z) = f p * z^j := by
  obtain ⟨a,rfl⟩ := h
  exact simultaneous _ _ _ _

theorem total_circle (s : Finset ℕ) (a : ℕ → Form) (h : ∀ n ∈ s, homogeneous n (a n))
    (p : Point) :
    (∫⁻ θ, mag (∑ n ∈ s, a n (p.1*phase θ,p.2*phase θ)) ∂angleLaw) =
      ∑ n ∈ s, mag (a n p) := by
  refine Eq.trans (lintegral_congr fun θ => ?_) (circular s (fun n => a n p))
  exact congrArg mag (sum_congr rfl fun n hn => homo_rotate (h n hn) p _)

theorem partial_circle (n : ℕ) (x : ℕ → ℂ) (p : Point) :
    (∫⁻ θ, mag (hom n x (p.1,p.2*phase θ)) ∂angleLaw) =
      ∑ j ∈ range (n+1), mag (x j) * mag p.1 ^ (n-j) * mag p.2 ^ j := by
  have hp (z : ℂ) (m : ℕ) : mag (z^m) = mag z ^ m := by
    induction m with
    | zero => simp [mag]
    | succ m ih => rw [pow_succ,mag_mul,ih,pow_succ]
  have h := circular (range (n+1)) (fun j => x j * p.1^(n-j) * p.2^j)
  simp only [mag_mul,hp] at h
  simpa only [hom,mul_pow,mul_assoc] using h

end CountingBounds.PairTest
end

/-!
# Radial Gaussian tests realize geometric weights exactly
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

def law := (heat 1).map pack
def size (x : ℂ) := ‖x‖^2

@[fun_prop] theorem size_cont : Continuous size := continuous_norm.pow 2
@[fun_prop] theorem size_meas : Measurable size := size_cont.measurable
theorem size_pos (x : ℂ) : 0 ≤ size x := sq_nonneg _

@[fun_prop] theorem basisK_cont (z : ℝ) : Continuous (basisK z) := by unfold basisK; fun_prop
@[fun_prop] theorem basisL_cont (z : ℝ) : Continuous (basisL z) := by unfold basisL; fun_prop
theorem basisK_pos (hz : 0 < z) (x : ℝ) : 0 < basisK z x := by unfold basisK; positivity

theorem law_formula {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂law) = ENNReal.ofReal (1/π) * ∫⁻ x, F x * density 1 x := by
  rw [law,lintegral_map hF pack_meas,pack_heat _ _ hF,mul_one]

theorem weighted_density (hz : 0 < z) (x : ℂ) :
    ENNReal.ofReal (basisK z (size x)) * density 1 x =
      ENNReal.ofReal (1/z) * density z x := by
  unfold Polar.density basisK size
  rw [ENNReal.ofReal_mul (by positivity),mul_assoc]
  change _ * (ex _ * _) = _
  rw [←ex_add]
  congr 2
  ring

theorem moment_formula (hz : 0 < z) (j : ℕ) :
    (∫⁻ x, ENNReal.ofReal (size x ^ j * basisK z (size x)) ∂law) =
      ENNReal.ofReal ((j.factorial:ℝ)*z^j) := by
  have hm : Measurable (fun x => ENNReal.ofReal (size x ^ j * basisK z (size x))) :=
    ((size_meas.pow_const _).mul ((basisK_cont z).measurable.comp size_meas)).ennreal_ofReal
  have hi (x : ℂ) :
      ENNReal.ofReal (size x ^ j * basisK z (size x)) * density 1 x =
        ENNReal.ofReal (1/z) * ((mag x)^j * density z x) := by
    rw [ENNReal.ofReal_mul (pow_nonneg (size_pos x) j),mul_assoc,weighted_density hz,
      ENNReal.ofReal_pow (size_pos x),mul_left_comm]
    rfl
  rw [law_formula hm]
  simp_rw [hi]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,radial hz,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp := Real.pi_pos
  rw [pow_succ]
  field_simp

instance : IsProbabilityMeasure law := by
  constructor
  simpa [basisK] using moment_formula one_pos 0

theorem radial_mean (hz : 0 < z) (j : ℕ) :
    Mean law (fun x => size x ^ j * basisK z (size x)) ((j.factorial:ℝ)*z^j) :=
  Mean.of_nonneg ((size_meas.pow_const _).mul ((basisK_cont z).measurable.comp size_meas))
    (fun x => mul_nonneg (pow_nonneg (size_pos x) j) (basisK_pos hz _).le)
    (by positivity) (moment_formula hz j)

theorem plain_mean (j : ℕ) : Mean law (fun x => size x ^ j) (j.factorial:ℝ) := by
  simpa [basisK] using radial_mean one_pos j

end CountingBounds.PairTest
end
