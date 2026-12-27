module

public import CountingBounds.Certificate.Rotation

@[expose] public section

/-!
# Finite second moments and signed tests with at most quadratic growth
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {w : Ω → ℝ} {x : Ω → ℂ}
  {w' : Ω' → ℝ} {x' : Ω' → ℂ} {φ : ℂ → ℝ} {G : Point → ℝ}

def cap (z : ℂ) := 1 + size z
@[fun_prop] theorem cap_cont : Continuous cap := by unfold cap;fun_prop
@[fun_prop] theorem cap_meas : Measurable cap := cap_cont.measurable
theorem cap_ge (z : ℂ) : 1 ≤ cap z := le_add_of_nonneg_right (size_pos z)
theorem cap_pos (z : ℂ) : 0 ≤ cap z := zero_le_one.trans (cap_ge z)

def small (φ : ℂ → ℝ) := Measurable φ ∧ ∃ C : ℝ, ∀ z, |φ z| ≤ C * cap z

def guarded (G : Point → ℝ) := Measurable G ∧
  ∃ C : ℝ, ∀ z : Point, |G z| ≤ C * (cap z.1 * cap z.2)

structure Sample (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) : Prop where
  weight : Measurable w
  coord : Measurable x
  pos : ∀ ω, 0 ≤ w ω
  finite : Integrable (fun ω => w ω * cap (x ω)) μ

theorem Sample.plain (h : Sample μ w x) : Integrable w μ := by
  apply h.finite.mono' h.weight.aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.pos ω)]
    exact le_mul_of_one_le_right (h.pos ω) (cap_ge _)

theorem Sample.test_int (h : Sample μ w x) (hφ : small φ) :
    Integrable (fun ω => w ω * φ (x ω)) μ := by
  obtain ⟨hm,C,hC⟩ := hφ
  apply (h.finite.const_mul C).mono' (h.weight.mul (hm.comp h.coord)).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Pi.mul_apply,Function.comp_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.pos ω),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC _) (h.pos ω)

def poly (P : Polynomial ℂ) (z : ℂ) := size (P.eval z)
@[fun_prop] theorem poly_cont (P : Polynomial ℂ) : Continuous (poly P) :=
  size_cont.comp P.continuous
theorem poly_pos (P : Polynomial ℂ) (z : ℂ) : 0 ≤ poly P z := size_pos _

theorem poly_int (P : Polynomial ℂ) : Integrable (fun z => poly P z * cap z) law := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    apply ((hp.add hq).const_mul 2).mono'
      (((poly_cont _).mul cap_cont).measurable.aestronglyMeasurable)
    refine ae_of_all _ fun z => ?_
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (poly_pos _ _) (cap_pos _))]
    simp only [Pi.add_apply,←add_mul,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (cap_pos _)
    unfold poly size
    rw [Polynomial.eval_add]
    linarith [parallelogram_law_with_norm ℝ (P.eval z) (Q.eval z),sq_nonneg ‖P.eval z-Q.eval z‖]
  | monomial n a =>
    refine (((plain_mean n).1.add (plain_mean (n+1)).1).const_mul (size a)).congr
      (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply,poly,Polynomial.eval_monomial,size_mul,cap]
    rw [show size (z^n) = size z ^ n from by rw [size,size,norm_pow,pow_right_comm],pow_succ]
    ring

theorem poly_sample (P : Polynomial ℂ) : Sample law (poly P) id :=
  ⟨(poly_cont P).measurable,measurable_id,poly_pos P,poly_int P⟩

def Tests (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) : Prop := Sample μ w x ∧
  ∀ φ : ℂ → ℝ, small φ →
    (∀ P : Polynomial ℂ, 0 ≤ ∫ z, poly P z * φ z ∂law) → 0 ≤ ∫ ω, w ω * φ (x ω) ∂μ

end CountingBounds.PairTest
end

/-!
# Uniform absolute bounds for each kernel and its generator
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

def safe (k : ℝ → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → |k x| ≤ C

theorem safe.add (hk : safe k) (hl : safe l) : safe (fun x => k x + l x) := by
  obtain ⟨A,ha,hA⟩ := hk
  obtain ⟨B,hb,hB⟩ := hl
  exact ⟨A+B,add_nonneg ha hb,fun x hx => (abs_add_le _ _).trans
    (add_le_add (hA x hx) (hB x hx))⟩

theorem safe.mul (hk : safe k) (c : ℝ) : safe (fun x => c*k x) := by
  obtain ⟨A,ha,hA⟩ := hk
  exact ⟨|c| * A,by positivity,fun x hx => (abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hA x hx) (abs_nonneg c))⟩

theorem kernel_bounded (hz : 0 < z) (hu : z ≤ 1) : safe (basisK z) ∧ safe (basisL z) := by
  let c := 1/z - 1
  have hc : 0 ≤ c := sub_nonneg.mpr ((le_div_iff₀ hz).mpr (by linarith))
  constructor
  · refine ⟨1/z,by positivity,fun x hx => ?_⟩
    rw [abs_of_pos (basisK_pos hz _),basisK]
    apply mul_le_of_le_one_right (by positivity)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hx)
  refine ⟨c*(1/z),by positivity,fun x hx => ?_⟩
  have he : |c*x-1| ≤ exp (c*x) := by
    rw [abs_le]
    constructor <;>linarith [Real.add_one_le_exp (c*x),mul_nonneg hc hx]
  have hid : basisL z x = c*(1/z) * ((c*x-1) / exp (c*x)) := by
    unfold basisL basisK
    change (c^2*x-c)*(1/z * exp (-c*x)) = _
    rw [neg_mul,Real.exp_neg,div_eq_mul_inv (c*x-1)]
    ring
  rw [hid,abs_mul,abs_of_nonneg (by positivity : 0 ≤ c*(1/z)),abs_div,
    abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (exp_pos _)).mpr he)

theorem Family.safe (h : Family f k l) : safe k ∧ safe l := by
  induction h with
  | atom hz hu => exact kernel_bounded hz hu
  | add _ _ hi hj => exact ⟨hi.1.add hj.1,hi.2.add hj.2⟩
  | mul _ _ hi => exact ⟨hi.1.mul _,hi.2.mul _⟩

end CountingBounds.PairTest
end

/-!
# Testing separately in the two independent variables
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {w : Ω → ℝ} {x : Ω → ℂ}
  {w' : Ω' → ℝ} {x' : Ω' → ℂ} {φ : ℂ → ℝ} {G : Point → ℝ}

theorem guarded.swap (h : guarded G) : guarded (fun p => G p.swap) := by
  obtain ⟨hm,C,hC⟩ := h
  refine ⟨hm.comp measurable_swap,C,fun z => ?_⟩
  simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm (cap z.2)] using hC z.swap

variable [SFinite μ] [SFinite ν]

def joint (w : Ω → ℝ) (x : Ω → ℂ) (w' : Ω' → ℝ) (x' : Ω' → ℂ) (G : Point → ℝ)
    (p : Ω × Ω') := w p.1 * w' p.2 * G (x p.1,x' p.2)

omit [SFinite μ] [SFinite ν] in
theorem Sample.joint_int (h : Sample μ w x) (h' : Sample ν w' x') (hg : guarded G) :
    Integrable (joint w x w' x' G) (μ.prod ν) := by
  obtain ⟨hm,C,hC⟩ := hg
  have hf : Measurable (joint w x w' x' G) :=
    ((h.weight.comp measurable_fst).mul (h'.weight.comp measurable_snd)).mul
      (hm.comp ((h.coord.comp measurable_fst).prodMk (h'.coord.comp measurable_snd)))
  apply ((h.finite.mul_prod h'.finite).const_mul C).mono' hf.aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [joint,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (h.pos _) (h'.pos _))]
  exact (mul_le_mul_of_nonneg_left (hC (x p.1,x' p.2))
    (mul_nonneg (h.pos _) (h'.pos _))).trans (le_of_eq (by dsimp;ring))

def slice (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) (G : Point → ℝ) (z : ℂ) :=
  ∫ ω, w ω * G (z,x ω) ∂μ

theorem Sample.slice_small (h : Sample μ w x) (hg : guarded G) : small (slice μ w x G) := by
  obtain ⟨hm,C,hC⟩ := hg
  refine ⟨(StronglyMeasurable.integral_prod_right (ν := μ)
    (f := fun z ω => w ω * G (z,x ω)) (((h.weight.comp measurable_snd).mul
    (hm.comp (measurable_fst.prodMk (h.coord.comp measurable_snd)))).stronglyMeasurable)).measurable,
    C * ∫ ω, w ω * cap (x ω) ∂μ,fun z => ?_⟩
  have hφ : small (fun y => G (z,y)) :=
    ⟨hm.comp (measurable_const.prodMk measurable_id),C * cap z,fun y => by
      rw [mul_assoc];exact hC _⟩
  rw [slice,←Real.norm_eq_abs,mul_right_comm,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (h.test_int hφ).norm
    (h.finite.const_mul _) fun ω => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.pos _)]
  exact (mul_le_mul_of_nonneg_left (hC (z,x ω)) (h.pos _)).trans (le_of_eq (by dsimp;ring))

theorem first (h : Sample μ w x) (h' : Sample ν w' x') (hg : guarded G) :
    (∫ p, joint w x w' x' G p ∂μ.prod ν) = ∫ a, w a * slice ν w' x' G (x a) ∂μ := by
  rw [integral_prod _ (h.joint_int h' hg)]
  simp only [slice,joint,mul_assoc,integral_const_mul]

theorem second (h : Sample μ w x) (h' : Sample ν w' x') (hg : guarded G) :
    (∫ p, joint w x w' x' G p ∂μ.prod ν) =
      ∫ b, w' b * slice μ w x (fun p => G p.swap) (x' b) ∂ν := by
  rw [integral_prod_symm _ (h.joint_int h' hg)]
  simp only [slice,joint,Prod.swap_prod_mk,mul_comm (w _) (w' _),mul_assoc,integral_const_mul]

theorem Tests.tensor (h : Tests μ w x) (h' : Tests ν w' x') (hg : guarded G)
    (ht : ∀ P Q : Polynomial ℂ,
      0 ≤ ∫ p, joint (poly P) id (poly Q) id G p ∂pairLaw) :
    0 ≤ ∫ p, joint w x w' x' G p ∂μ.prod ν := by
  rw [first h.1 h'.1 hg]
  apply h.2 _ (h'.1.slice_small hg)
  intro P
  change 0 ≤ ∫ z, poly P z * slice ν w' x' G (id z) ∂law
  rw [←first (poly_sample P) h'.1 hg,second (poly_sample P) h'.1 hg]
  apply h'.2 _ ((poly_sample P).slice_small hg.swap)
  intro Q
  exact (second (poly_sample P) (poly_sample Q) hg) ▸ ht P Q

end CountingBounds.PairTest
end

/-!
# Admissible growth of the physical two-signal tests
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar Finset
variable {z : ℝ} {f g : ℕ → ℝ} {k l : ℝ → ℝ} {n j : ℕ}

variable {G H : Point → ℝ}

theorem guarded.add (h : guarded G) (i : guarded H) : guarded (fun z => G z + H z) := by
  obtain ⟨hm,C,hC⟩ := h
  obtain ⟨im,D,hD⟩ := i
  exact ⟨hm.add im,C+D,fun p => (abs_add_le _ _).trans ((add_le_add (hC p) (hD p)).trans_eq
    (add_mul _ _ _).symm)⟩

theorem guarded.sub (h : guarded G) (i : guarded H) : guarded (fun z => G z - H z) := by
  obtain ⟨hm,C,hC⟩ := h
  obtain ⟨im,D,hD⟩ := i
  exact ⟨hm.sub im,C+D,fun p => (abs_sub _ _).trans ((add_le_add (hC p) (hD p)).trans_eq
    (add_mul _ _ _).symm)⟩

theorem guarded.mul (h : guarded G) (c : ℝ) : guarded (fun z => c * G z) := by
  obtain ⟨hm,C,hC⟩ := h
  exact ⟨measurable_const.mul hm,|c| * C,fun p => by
    rw [abs_mul,mul_assoc];exact mul_le_mul_of_nonneg_left (hC p) (abs_nonneg _)⟩

theorem guarded.const (c : ℝ) : guarded (fun _ => c) :=
  ⟨measurable_const,|c|,fun _ => le_mul_of_one_le_right (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le (cap_ge _) (cap_ge _))⟩

theorem guarded.right (h : guarded G) (hm : Continuous k) (hs : safe k) :
    guarded (fun p => G p * price k (mix p)) := by
  obtain ⟨hg,C,hC⟩ := h
  obtain ⟨D,hD,hd⟩ := hs
  refine ⟨hg.mul ((price_cont hm).comp mix_cont).measurable,D*C,fun p => ?_⟩
  rw [abs_mul,mul_comm,mul_assoc]
  exact mul_le_mul (hd _ (size_pos _)) (hC p) (abs_nonneg _) hD

theorem guarded.energy : guarded total := by
  refine ⟨total_cont.measurable,1,fun p => ?_⟩
  rw [one_mul,total,abs_of_nonneg (add_nonneg (size_pos _) (size_pos _))]
  unfold cap
  linarith [mul_nonneg (size_pos p.1) (size_pos p.2)]

theorem guarded.hit : guarded (fun p => size (strike (mix p))) := by
  refine ⟨(size_cont.comp (strike_cont.comp mix_cont)).measurable,1,fun p => ?_⟩
  rw [one_mul,abs_of_nonneg (size_pos _),mix_strike,size_mul]
  unfold cap
  linarith [size_pos p.1,size_pos p.2]

theorem guarded.value (hm : Continuous k) (hs : safe k) :
    guarded (fun p => price k (mix p)) := by
  simpa only [one_mul] using (guarded.const 1).right hm hs

theorem guarded.reward (h : Family f k l) :
    guarded (fun p => price k (mix p) * size (strike (mix p))) := by
  simpa only [mul_comm (size _)] using guarded.hit.right h.cont.1 h.safe.1

theorem guarded.bill_bound (h : Family f k l) (e a r : ℝ) :
    guarded (fun p => bill k l e a r (mix p)) := by
  simp only [bill,mix_total,target]
  have h₁ := guarded.const 1
  have h₂ := guarded.value h.cont.1 h.safe.1
  have h₃ := guarded.value h.cont.2 h.safe.2
  have h₄ := guarded.energy.right h.cont.1 h.safe.1
  exact (((((h₁.mul _).add (((h₃.mul _).sub h₄).mul _)).add (h₂.mul _)).add
    (guarded.reward h)).add ((guarded.energy.sub (h₁.mul _)).mul _)).add (guarded.energy.mul _)

end CountingBounds.PairTest
end

/-!
# All aggregate quantities are genuine unnormalized integrals
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {w : Ω → ℝ} {x : Ω → ℂ}
  {w' : Ω' → ℝ} {x' : Ω' → ℂ} {φ : ℂ → ℝ} {G : Point → ℝ}
variable {f : ℕ → ℝ} {k l : ℝ → ℝ} {e a r : ℝ} [SFinite μ]

def energy (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) := ∫ ω, w ω * size (x ω) ∂μ
def amount (μ : Measure Ω) (w : Ω → ℝ) := ∫ ω, w ω ∂μ
def amount2 (μ : Measure Ω) (w : Ω → ℝ) (x : Ω → ℂ) (G : Point → ℝ) :=
  ∫ p, joint w x w x G p ∂μ.prod μ

def val (k : ℝ → ℝ) (p : Point) := price k (mix p)
def loss (k : ℝ → ℝ) (p : Point) := total p * val k p
def payoff (k : ℝ → ℝ) (p : Point) := val k p * (size p.1 * size p.2)

theorem small_size : small size :=
  ⟨size_meas,1,fun z => by
    rw [abs_of_nonneg (size_pos _),one_mul]
    exact le_add_of_nonneg_left zero_le_one⟩

theorem Sample.amount_mean (h : Sample μ w x) :
    Mean (μ.prod μ) (fun p => w p.1 * w p.2) ((amount μ w)^2) := by
  rw [sq]
  have hm : Mean μ w (amount μ w) := ⟨h.plain,rfl⟩
  exact hm.prod hm

theorem Sample.energy_mean (h : Sample μ w x) :
    Mean (μ.prod μ) (joint w x w x total) (2*energy μ w x*amount μ w) := by
  have hm : Mean μ w (amount μ w) := ⟨h.plain,rfl⟩
  have hr : Mean μ (fun ω => w ω * size (x ω)) (energy μ w x) :=
    ⟨h.test_int small_size,rfl⟩
  refine ((hr.prod hm).add (hm.prod hr)).congr (fun p => ?_) (by ring)
  unfold joint total;ring

omit [SFinite μ] in
theorem Sample.mean2 (h : Sample μ w x) (hg : guarded G) :
    Mean (μ.prod μ) (joint w x w x G) (amount2 μ w x G) := ⟨h.joint_int h hg,rfl⟩

theorem Sample.target_mean (h : Sample μ w x) (hk : Family f k l) (e a r : ℝ) :
    Mean (μ.prod μ) (joint w x w x (fun p => bill k l e a r (mix p)))
      (target e a r ((amount μ w)^2) (2*energy μ w x*amount μ w)
        (amount2 μ w x (val k)) (amount2 μ w x (val l)) (amount2 μ w x (loss k))
        (amount2 μ w x (payoff k))) := by
  have hg : guarded (payoff k) := by
    have hi := guarded.reward hk
    simp only [mix_strike,size_mul] at hi
    exact hi
  refine (h.amount_mean.target_eq h.energy_mean
    (h.mean2 (G := val k) (guarded.value hk.cont.1 hk.safe.1))
    (h.mean2 (G := val l) (guarded.value hk.cont.2 hk.safe.2))
    (h.mean2 (G := loss k) (guarded.energy.right hk.cont.1 hk.safe.1))
    (h.mean2 hg) e a r).congr (fun p => ?_) rfl
  simp only [joint,bill,mix_total,mix_strike,size_mul,loss,payoff,val]
  rw [mul_comm _ (target _ _ _ _ _ _ _ _ _),target_mul,one_mul]
  simp only [mul_comm (w p.1 * w p.2)]

end CountingBounds.PairTest
end

/-!
# The center inequality for arbitrary finite weighted samples passing the single-variable tests
-/

noncomputable section
namespace CountingBounds.PairTest
open Filter Set
open scoped ENNReal Topology

open Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Compensation
open scoped Classical

open Polar
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {w : Ω → ℝ} {x : Ω → ℂ}
  {w' : Ω' → ℝ} {x' : Ω' → ℂ} {φ : ℂ → ℝ} {G : Point → ℝ}
variable {f : ℕ → ℝ} {k l : ℝ → ℝ} {e a r : ℝ} [SFinite μ]

theorem Tests.transfer (h : Tests μ w x) (hg : Good G)
    (hc : guarded (fun p => G (mix p))) :
    0 ≤ amount2 μ w x (fun p => G (mix p)) := by
  apply h.tensor h hc
  intro P Q
  simpa only [joint,poly,id_eq,mul_comm _ (G _)] using hg.separate P Q

theorem Tests.energy_le (h : Tests μ w x) (hm : 0 < amount μ w) :
    amount μ w ≤ energy μ w x := by
  have ht := h.transfer good_energy (by
    simp only [mix_total]; exact guarded.energy.sub (guarded.const _))
  have hc : Mean (μ.prod μ) (joint w x w x (fun p => total (mix p) - 2))
      (2*energy μ w x*amount μ w - 2*(amount μ w)^2) := by
    refine (h.1.energy_mean.sub (h.1.amount_mean.mul 2)).congr (fun p => ?_) rfl
    simp only [joint,mix_total];ring
  rw [amount2,hc.2] at ht
  apply le_of_mul_le_mul_right _ hm
  linarith

theorem Tests.price_range (h : Tests μ w x) (hk : Family f k l) (hc : close e f) :
    0 ≤ amount2 μ w x (val k) ∧ amount2 μ w x (val k) ≤ (1551/1000+e)*(amount μ w)^2 := by
  have hv : guarded (val k) := guarded.value hk.cont.1 hk.safe.1
  refine ⟨h.transfer (good_price hk hc) hv,?_⟩
  have ht := h.transfer (good_cap hk hc) ((guarded.const _).sub hv)
  have hi : Mean (μ.prod μ) (joint w x w x (fun p => 1551/1000+e-price k (mix p)))
      ((1551/1000+e)*(amount μ w)^2 - amount2 μ w x (val k)) := by
    refine ((h.1.amount_mean.mul _).sub (h.1.mean2 hv)).congr (fun p => ?_) rfl
    simp only [joint,val];ring
  rw [amount2,hi.2] at ht
  exact sub_nonneg.mp ht

theorem Tests.center (h : Tests μ w x) (hk : Family f k l) (hc : close e f)
    (he : 0 ≤ e) (hu : e ≤ 1/4) (ha : 1 ≤ a) (hr : 1 ≤ r) :
    0 ≤ target e a r ((amount μ w)^2) (2*energy μ w x*amount μ w)
      (amount2 μ w x (val k)) (amount2 μ w x (val l)) (amount2 μ w x (loss k))
      (amount2 μ w x (payoff k)) := by
  rw [←(h.1.target_mean hk e a r).2]
  exact h.transfer (good_bill hk hc he hu ha hr) (guarded.bill_bound hk e a r)

end CountingBounds.PairTest
end
