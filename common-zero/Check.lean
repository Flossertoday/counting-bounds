import CountingBounds

/- Independent theorem statements for the common-zero argument.
   Each theorem uses the already built library. This file is outside the library,
   supplies no axioms to it and never changes its dependency graph.
   The tests spell out the experiments again to make changes of convention fail.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Paper
noncomputable section
open CountingBounds CountingBounds.Hidden CountingBounds.Hidden.Drivers
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Classical

universe u v
variable {S : Type u} [MeasurableSpace S] {Γ : Type v} [MeasurableSpace Γ]

-- Page 1. The point measure has unit intensity in the positive quadrant.
def poisson (P : Measure Γ) (N : Γ → Measure (ℝ × ℝ)) : Prop :=
  ∀ (I : Type) [Fintype I] (D : I → Set (ℝ × ℝ)),
    (∀ i, MeasurableSet (D i)) → (∀ i, Bornology.IsBounded (D i)) →
    (∀ i, D i ⊆ Ioi 0 ×ˢ Ioi 0) → Pairwise (Function.onFun Disjoint D) →
    ∀ k : I → ℕ, P {w | ∀ i, N w (D i) = k i} =
      ∏ i, let a := (volume.prod volume) (D i)
           ENNReal.ofReal (exp (-a.toReal)) * a ^ k i / (k i).factorial

-- The command sees the seed and past hit times. In particular the heights
-- of the Poisson points are absent from the generating family.
@[instance_reducible] def observed (S : Type u) [MeasurableSpace S] (t : ℝ) : MeasurableSpace (S × Record) :=
  MeasurableSpace.generateFrom {B |
    (∃ H : Set S, MeasurableSet H ∧ B = Prod.fst ⁻¹' H) ∨
    (∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Iic t ∧ B = {q | ∃ i, q.2.2 i ∈ A})}

@[instance_reducible] def controls (S : Type u) [MeasurableSpace S] : MeasurableSpace ((S × Record) × ℝ) :=
  MeasurableSpace.generateFrom {B | ∃ (u : ℝ) (A : Set (S × Record)),
    MeasurableSet[observed S u] A ∧ B = A ×ˢ Ioi u}

abbrev Experiment (S : Type u) (Γ : Type v) := Space × S × Γ
abbrev Command (S : Type u) := S × Record → ℝ → ℝ × ℝ

def position (t : ℝ) (w : Space) : ℝ × ℝ :=
  (w.1.1 + w.2.1.w t.toNNReal / √2, w.1.2 + w.2.2.w t.toNNReal / √2)

def rate (A : Command S) (Y : Experiment S Γ → Record) (w : Experiment S Γ) (t : ℝ) :=
  ((position t w.1).1 - (A (w.2.1,Y w) t).1)^2 +
  ((position t w.1).2 - (A (w.2.1,Y w) t).2)^2

def counter (Q : Measure (Experiment S Γ)) (N : Γ → Measure (ℝ × ℝ)) (t : ℝ)
    (A : Command S) (Y : Experiment S Γ → Record) : Prop :=
  ∀ᵐ w ∂Q, Monotone (Y w).2 ∧
    ((N w.2.2).restrict {b | 0 < b.1 ∧ b.1 ≤ t ∧ 0 < b.2 ∧
      b.2 ≤ rate A Y w b.1}).map Prod.fst =
        ∑ j, Measure.dirac ((Y w).2 j)

def loss (Q : Measure (Experiment S Γ)) (t : ℝ) (A : Command S)
    (Y : Experiment S Γ → Record) :=
  ∫⁻ w, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (rate A Y w s) ∂volume ∂Q

def allowed (Q : Measure (Experiment S Γ)) (N : Γ → Measure (ℝ × ℝ)) (t : ℝ)
    (A : Command S) (Y : Experiment S Γ → Record) : Prop :=
  Measurable[controls S] (Function.uncurry A) ∧ Measurable Y ∧
    counter Q N t A Y ∧ loss Q t A Y < ∞

variable {W : Measure DriverPath} [IsProbabilityMeasure W] {P : Measure Γ}
    [IsProbabilityMeasure P] {p : Measure (ℝ × ℝ)} [IsProbabilityMeasure p]
    {ρ : Measure S} [IsProbabilityMeasure ρ]

-- Page 1. One seed and policy for the entire positive time axis.
def total (p : Measure (ℝ × ℝ)) (W : Measure DriverPath) (P : Measure Γ)
    (N : Γ → Measure (ℝ × ℝ)) : Set (ℝ≥0∞ × ℝ≥0∞) :=
  {r | ∃ (B : Type u) (_ : MeasurableSpace B) (σ : Measure B) (a : Command B)
         (Y : ℝ → Experiment B Γ → Record),
    let Q := (p.prod (W.prod W)).prod (σ.prod P)
    IsProbabilityMeasure σ ∧ (∀ t, 0 < t → allowed Q N t a (Y t)) ∧
      r.1 = limsup (fun t => (∫⁻ w, ((Y t w).1 : ℝ≥0∞) ∂Q) / ENNReal.ofReal t) atTop ∧
      r.2 = limsup (fun t => loss Q t a (Y t) / ENNReal.ofReal t) atTop}

-- Pages 1 and 5. Recompute the constants and the transient independently.
def slope : ℝ := √42 / 3 - 1

def price : ℝ := 1 / (1 / 2 + √(1 + 2 * ((12 + √42) / 34)^2))

def transient (T : ℝ) : ℝ :=
  slope * (T - tanh T) - price * (tanh T / 2 + log (1 + tanh T))

def standard : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity fun z =>
    ENNReal.ofReal (1 / π) * ENNReal.ofReal (exp (-(z.1^2 + z.2^2)))

theorem standard_eq : standard = heat 1 := by
  simp only [standard,heat,ex,q,mul_one,div_one,neg_one_mul]

theorem signal_eq : position = signal := by
  funext t x
  ext <;> simp [position,signal,scaleCoord,div_eq_mul_inv,mul_comm]

-- All priors. Both expectations may be infinite.
theorem window_bounds (T : ℝ) (hT : 0 < T)
    (hw : IsBrownianReal (fun t (w : DriverPath) => w.w t) W)
    (N : Γ → Measure (ℝ × ℝ)) (hm : Measurable N) (hn : poisson P N)
    (a : Command S) (ha : Measurable[controls S] (Function.uncurry a))
    (Y : Experiment S Γ → Record) (hy : Measurable Y)
    (hY : counter ((p.prod (W.prod W)).prod (ρ.prod P)) N T a Y) :
    let Q := (p.prod (W.prod W)).prod (ρ.prod P)
    let n := ∫⁻ w, ((Y w).1 : ℝ≥0∞) ∂Q
    n = loss Q T a Y ∧ ENNReal.ofReal (transient T) ≤ n ∧ ENNReal.ofReal (log (cosh T)) ≤ n := by
  unfold counter rate at hY
  unfold loss rate
  simp only [signal_eq, ← mem_Ioc, ← and_assoc] at hY
  rw [signal_eq]
  exact CountingBounds.Paper.window_bounds (p := p) (ρ := ρ) hw
    (CountingBounds.Paper.raw_poisson N hm hn) hT ha hy hY

-- Starting with the area density exp(-|z|²)/π.
theorem gaussian_start (T : ℝ) (hT : 0 < T)
    (hw : IsBrownianReal (fun t (w : DriverPath) => w.w t) W)
    (N : Γ → Measure (ℝ × ℝ)) (hm : Measurable N) (hn : poisson P N)
    (a : Command S) (ha : Measurable[controls S] (Function.uncurry a))
    (Y : Experiment S Γ → Record) (hy : Measurable Y)
    (hY : counter ((standard.prod (W.prod W)).prod (ρ.prod P)) N T a Y) :
    let Q := (standard.prod (W.prod W)).prod (ρ.prod P)
    let n := ∫⁻ w, ((Y w).1 : ℝ≥0∞) ∂Q
    n = loss Q T a Y ∧ ENNReal.ofReal (slope * T - price) ≤ n := by
  unfold counter rate at hY
  unfold loss rate
  simp only [signal_eq, standard_eq, ← mem_Ioc, ← and_assoc] at hY
  rw [signal_eq,standard_eq]
  exact CountingBounds.Paper.gaussian (ρ := ρ) hw
    (CountingBounds.Paper.raw_poisson N hm hn) hT ha hy hY

-- A single policy and one seed law across all horizons.
theorem long_run (hw : IsBrownianReal (fun t (w : DriverPath) => w.w t) W)
    (N : Γ → Measure (ℝ × ℝ)) (hm : Measurable N) (hn : poisson P N)
    (h₂ : (∫⁻ z, ENNReal.ofReal (z.1^2+z.2^2) ∂p) < ∞) :
    let V := total.{u} p W P N
    V.Nonempty ∧ Prod.fst '' V = Prod.snd '' V ∧
      ENNReal.ofReal slope ≤ sInf (Prod.fst '' V) ∧
      ENNReal.ofReal slope ≤ sInf (Prod.snd '' V) :=
  CountingBounds.Paper.long_run.{u} hw N hm hn h₂

-- A new command and even a new source of independent randomness at every horizon.
theorem uniform_rate (hw : IsBrownianReal (fun t (w : DriverPath) => w.w t) W)
    (N : Γ → Measure (ℝ × ℝ)) (hm : Measurable N) (hn : poisson P N)
    {I : ℝ → Type u} [∀ t, MeasurableSpace (I t)]
    (σ : ∀ t, Measure (I t)) [∀ t, IsProbabilityMeasure (σ t)]
    (a : ∀ t, Command (I t)) (Y : ∀ t, Experiment (I t) Γ → Record)
    (ha : ∀ t, 0 < t → Measurable[controls (I t)] (Function.uncurry (a t)))
    (hy : ∀ t, 0 < t → Measurable (Y t))
    (hY : ∀ t, 0 < t → counter ((p.prod (W.prod W)).prod ((σ t).prod P)) N t (a t) (Y t)) :
    ENNReal.ofReal slope ≤ liminf (fun t => (∫⁻ w, ((Y t w).1 : ℝ≥0∞)
      ∂(p.prod (W.prod W)).prod ((σ t).prod P)) / ENNReal.ofReal t) atTop := by
  unfold counter rate at hY
  simp only [signal_eq, ← mem_Ioc, ← and_assoc] at hY
  exact CountingBounds.Paper.uniform_rate (p := p) hw
    (CountingBounds.Paper.raw_poisson N hm hn) σ a Y ha hy hY

-- Page 4. Optimality concerns this ratio of coefficients.
theorem best_parameter :
    let f := fun y : ℝ => (3 / 2 + y) / (1 / 2 + √(1 + 2 * y^2))
    1 < slope ∧ IsGreatest (f '' Icc (0:ℝ) 1) slope ∧
      ∀ y, f y = slope ↔ y = (12 + √42) / 34 :=
  ⟨CountingBounds.Paper.one_lt_b, CountingBounds.Paper.ratio_maximum,
    CountingBounds.Paper.ratio_eq_b_iff⟩

-- Page 4. Use Lebesgue area densities and write the click law explicitly.
def normStatement (Q : Measure ℂ) (s : ℝ) :=
  Q ≪ volume ∧ 0 ≤ s ∧
    ENNReal.ofReal (s ^ 2) = ENNReal.ofReal (2 * π) * ∫⁻ z, Q.rnDeriv volume z ^ 2

def copies (Q : Measure ℂ) :=
  let r := ∫ z, ‖z‖^2 ∂Q
  let J := (ENNReal.ofReal r)⁻¹ • Q.withDensity (fun z => ENNReal.ofReal (‖z‖^2))
  IsProbabilityMeasure Q ∧ IsProbabilityMeasure J ∧ Integrable (fun z => ‖z‖^2) Q ∧ 1 ≤ r ∧
    ∃ (p : ℕ → ℝ) (m d s u : ℝ), (∀ j, 0 ≤ p j) ∧ HasSum p 1 ∧
      HasSum (fun j : ℕ => ((j : ℝ)+1) * p j) r ∧
      HasSum (fun j : ℕ => (1/2 : ℝ)^j * p j) m ∧
      HasSum (fun j : ℕ => ((j : ℝ)+1) * (1/2 : ℝ)^j * p j) d ∧
      m = (∫ z, 2 * exp (-(‖z‖^2)) ∂Q) ∧
      d = (∫ z, 4 * ‖z‖^2 * exp (-(‖z‖^2)) ∂Q) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, HasSum (fun j : ℕ => ((j : ℝ)+1) * t^j * p j)
        (∫ z, 1 / t^2 * ‖z‖^2 * exp (-(1/t-1) * ‖z‖^2) ∂Q)) ∧
      normStatement Q s ∧ normStatement J u ∧ m ≤ s ∧ s ≤ 1 ∧
      r^2 * u^2 ≤ r^2 - d^2/2 ∧ ∀ y ∈ Icc (0 : ℝ) 1,
        r*u - s ≤ (1/2 + √(1 + 2 * y^2)) * r - (3/2 + y)

theorem read_copies {Q : Measure ℂ} (h : CountingBounds.Paper.ProjectionBounds Q) : copies Q := by
  obtain ⟨hq,hj,hs,hu,hi,hr,⟨p,hp,_⟩,hm,hb,hc,hf⟩ := h
  have hM : PairTest.amount Q (fun _ => 1) = 1 := by simp [PairTest.amount]
  have he : PairTest.energy Q (fun _ => 1) id = ∫ z, ‖z‖^2 ∂Q := by
    simp [PairTest.energy,PairTest.size]
  have ha : PairTest.Sample Q (fun _ => 1) id := by
    refine ⟨measurable_const, measurable_id, fun _ => zero_le_one, ?_⟩
    simp only [PairTest.cap, id_eq, one_mul]
    exact (integrable_const (μ := Q) (1 : ℝ)).add hi
  refine ⟨hq,hj,hi,hr,p,_,_,_,_,hp.nonneg,(hM ▸ hp.mass),(he ▸ hp.rate),hp.peak,hp.drop,
    ?_,?_,?_,⟨hs.1,ENNReal.toReal_nonneg,hs.2.2⟩,⟨hu.1,ENNReal.toReal_nonneg,hu.2.2⟩,
    hm,hb,hc,hf⟩
  · simp only [CountingBounds.Paper.peak, PairTest.size, id_eq, one_mul]
  · simp only [CountingBounds.Paper.deficit, PairTest.size, id_eq, one_mul]
  · intro t ht
    simpa only [PairTest.size, id_eq, one_mul] using hp.scale ha ht.1 ht.2

-- The standard-start version is tested on the actual conditional distribution.
theorem gaussian_posterior (T : ℝ) (hT : 0 < T) (hp : p = standard)
    (hw : IsBrownianReal (fun t (w : DriverPath) => w.w t) W)
    (N : Γ → Measure (ℝ × ℝ)) (hm : Measurable N) (hn : poisson P N)
    (a : Command S) (ha : Measurable[controls S] (Function.uncurry a))
    (Y : Experiment S Γ → Record) (hy : Measurable Y)
    (hY : counter ((p.prod (W.prod W)).prod (ρ.prod P)) N T a Y) :
    let Q := (p.prod (W.prod W)).prod (ρ.prod P)
    let seen := fun w : Experiment S Γ => (w.2.1,Y w)
    let post := condDistrib (fun w : Experiment S Γ => position T w.1) seen Q
    ∀ᵐ d ∂Q.map seen, copies ((post d).map (fun z =>
      (⟨z.1 - (a d T).1, z.2 - (a d T).2⟩ : ℂ))) := by
  rw [standard_eq, ← Direction.unit_start hw] at hp
  subst p
  unfold counter rate at hY
  simp only [signal_eq, ← mem_Ioc, ← and_assoc] at hY
  rw [signal_eq]
  have h := CountingBounds.Paper.conditional_bounds (ρ := ρ) (y := 0) (i := 1) hw
    (CountingBounds.Paper.raw_poisson N hm hn) (.inr rfl) hT ha hy hY
  simp only [CountingBounds.Paper.v, one_ne_zero, ite_false, Direction.center,
    sqrt_one, Complex.ofReal_one, div_one] at h
  filter_upwards [h] with d hd using read_copies hd

-- At scale tanh T the same bounds hold for the posterior under any initial law.
theorem posterior (T : ℝ) (hT : 0 < T)
    (hw : IsBrownianReal (fun t (w : DriverPath) => w.w t) W)
    (N : Γ → Measure (ℝ × ℝ)) (hm : Measurable N) (hn : poisson P N)
    (a : Command S) (ha : Measurable[controls S] (Function.uncurry a))
    (Y : Experiment S Γ → Record) (hy : Measurable Y)
    (hY : counter ((p.prod (W.prod W)).prod (ρ.prod P)) N T a Y) :
    let Q := (p.prod (W.prod W)).prod (ρ.prod P)
    let seen := fun w : Experiment S Γ => (w.2.1,Y w)
    let post := condDistrib (fun w : Experiment S Γ => position T w.1) seen Q
    ∀ᵐ d ∂Q.map seen, copies ((post d).map (fun z =>
      (⟨z.1 - (a d T).1, z.2 - (a d T).2⟩ : ℂ) / (√(tanh T) : ℝ))) := by
  unfold counter rate at hY
  simp only [signal_eq, ← mem_Ioc, ← and_assoc] at hY
  rw [signal_eq]
  have h := CountingBounds.Paper.conditional_prior (p := p) (ρ := ρ) hw
    (CountingBounds.Paper.raw_poisson N hm hn) hT ha hy hY
  filter_upwards [h] with d hd using read_copies hd

-- Page 4. A centred Gaussian realizes the exact loss 1/2.
theorem centered_click :
    let G : Measure ℂ := volume.withDensity fun z =>
      ENNReal.ofReal (1 / π) * ENNReal.ofReal (exp (-(‖z‖ ^ 2)))
    let J := G.withDensity fun z => ENNReal.ofReal (‖z‖ ^ 2)
    (∫ z, ‖z‖ ^ 2 ∂G) = 1 ∧
    (∫ z, 4 * ‖z‖ ^ 2 * exp (-(‖z‖ ^ 2)) ∂G) = 1 ∧
    ENNReal.ofReal (2 * π) * (∫⁻ z, G.rnDeriv volume z ^ 2) = 1 ∧
    ENNReal.ofReal (2 * π) * (∫⁻ z, J.rnDeriv volume z ^ 2) = ENNReal.ofReal (1 / 2) := by
  intro G J
  have hg : G = PairTest.law := by
    rw [PairTest.law_density]
    unfold G PairTest.pdf
    simp only [Polar.density, ex, div_one, neg_one_mul]
  have hga : G ≪ volume := withDensity_absolutelyContinuous _ _
  have hja : J ≪ volume := (withDensity_absolutelyContinuous _ _).trans hga
  have hG : IsFiniteMeasure G := by
    rw [hg]
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    simpa only [pow_zero] using (PairTest.plain_mean 0).1
  have hJ : IsFiniteMeasure J := by
    unfold J
    rw [hg]
    apply isFiniteMeasure_withDensity_ofReal
    simpa [PairTest.size] using (PairTest.plain_mean 1).1.2
  rw [← CountingBounds.Paper.H_sq hga, ← CountingBounds.Paper.H_sq hja]
  unfold J
  rw [hg, CountingBounds.Paper.gaussian_H, one_pow]
  refine ⟨?_, ?_, rfl, CountingBounds.Paper.gaussian_click_sq⟩
  · simpa [PairTest.energy, PairTest.size] using CountingBounds.Paper.gaussian_energy
  · simpa [CountingBounds.Paper.deficit, PairTest.size] using CountingBounds.Paper.gaussian_deficit

end
end Paper

#print axioms CountingBounds.Paper.window_bounds
#print axioms CountingBounds.Paper.finite_horizon
#print axioms CountingBounds.Paper.gaussian
#print axioms CountingBounds.Paper.long_run
#print axioms CountingBounds.Paper.uniform_rate
#print axioms CountingBounds.Paper.ratio_maximum
#print axioms CountingBounds.Paper.ratio_eq_b_iff
#print axioms CountingBounds.Paper.one_lt_b
#print axioms CountingBounds.Paper.gaussian_projection
#print axioms CountingBounds.Paper.gaussian_H
#print axioms CountingBounds.Paper.gaussian_peak
#print axioms CountingBounds.Paper.probability_bounds
#print axioms CountingBounds.Paper.conditional_bounds
#print axioms CountingBounds.Paper.conditional_prior
#print axioms CountingBounds.Paper.raw_silence
#print axioms CountingBounds.Paper.per_record
#print axioms CountingBounds.Paper.raw_normalized
#print axioms CountingBounds.Paper.total_losses
#print axioms Paper.window_bounds
#print axioms Paper.gaussian_start
#print axioms Paper.long_run
#print axioms Paper.uniform_rate
#print axioms Paper.best_parameter
#print axioms Paper.gaussian_posterior
#print axioms Paper.posterior
#print axioms Paper.centered_click
