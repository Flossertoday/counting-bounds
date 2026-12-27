import CountingBounds

/-!
# Check the two bounds against the experiment

This file sits outside the proof library. It spells out the measurements, policy class,
and objectives again. Lean checks that the two library results imply these statements.
The shared path type `DriverPath` consists of continuous real paths starting at zero,
with the coordinate σ-algebra. The Brownian law is Mathlib's `IsBrownianReal`.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Paper
noncomputable section
open CountingBounds Hidden.Drivers
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Classical

universe u v
variable {S : Type u} [MeasurableSpace S] {Γ : Type v} [MeasurableSpace Γ]

abbrev Record := Σ n : ℕ, Fin n → ℝ
abbrev Source := (ℝ × ℝ) × DriverPath × DriverPath
abbrev Experiment (S : Type u) (Γ : Type v) := Source × S × Γ
abbrev Command (S : Type u) := S × Record → ℝ → ℝ × ℝ

/-- The driver has independent Poisson counts with means given by the areas
of disjoint bounded Borel sets in the positive time-height quadrant. -/
def poisson (P : Measure Γ) (M : Γ → Measure (ℝ × ℝ)) : Prop :=
  ∀ (I : Type) [Fintype I] (D : I → Set (ℝ × ℝ)),
    (∀ i, MeasurableSet (D i)) → (∀ i, Bornology.IsBounded (D i)) →
    (∀ i, D i ⊆ Ioi 0 ×ˢ Ioi 0) → Pairwise (Function.onFun Disjoint D) →
    ∀ k : I → ℕ, P {w | ∀ i, M w (D i) = k i} =
      ∏ i, let a := (volume.prod volume) (D i)
           ENNReal.ofReal (exp (-a.toReal)) * a ^ k i / (k i).factorial

/-- By time t the controller sees the seed and the times of accepted points. -/
@[instance_reducible] def observed (S : Type u) [MeasurableSpace S] (t : ℝ) :
    MeasurableSpace (S × Record) :=
  MeasurableSpace.generateFrom {B |
    (∃ H : Set S, MeasurableSet H ∧ B = Prod.fst ⁻¹' H) ∨
    (∃ H : Set ℝ, MeasurableSet H ∧ H ⊆ Iic t ∧ B = {x | ∃ i, x.2.2 i ∈ H})}

/-- A decision at time t may use observations through any time s strictly before t. -/
@[instance_reducible] def controls (S : Type u) [MeasurableSpace S] :
    MeasurableSpace ((S × Record) × ℝ) :=
  MeasurableSpace.generateFrom {B | ∃ (s : ℝ) (H : Set (S × Record)),
    MeasurableSet[observed S s] H ∧ B = H ×ˢ Ioi s}

def position (t : ℝ) (x : Source) : ℝ × ℝ :=
  (x.1.1 + x.2.1.w t.toNNReal / √2, x.1.2 + x.2.2.w t.toNNReal / √2)

def rate (a : Command S) (Y : Experiment S Γ → Record) (w : Experiment S Γ) (t : ℝ) :=
  ((position t w.1).1 - (a (w.2.1, Y w) t).1)^2 +
  ((position t w.1).2 - (a (w.2.1, Y w) t).2)^2

/-- The finite ordered list Y records exactly the times retained by thinning.
Only the first coordinate of each accepted point reaches the controller. -/
def counter (Q : Measure (Experiment S Γ)) (M : Γ → Measure (ℝ × ℝ)) (T : ℝ)
    (a : Command S) (Y : Experiment S Γ → Record) : Prop :=
  ∀ᵐ w ∂Q, Monotone (Y w).2 ∧
    ((M w.2.2).restrict {b | 0 < b.1 ∧ b.1 ≤ T ∧ 0 < b.2 ∧
      b.2 ≤ rate a Y w b.1}).map Prod.fst = ∑ j, Measure.dirac ((Y w).2 j)

def loss (Q : Measure (Experiment S Γ)) (T : ℝ) (a : Command S)
    (Y : Experiment S Γ → Record) :=
  ∫⁻ w, ∫⁻ t in Ioc 0 T, ENNReal.ofReal (rate a Y w t) ∂volume ∂Q

variable {W : Measure DriverPath} [IsProbabilityMeasure W]
    {P : Measure Γ} [IsProbabilityMeasure P] {p : Measure (ℝ × ℝ)} [IsProbabilityMeasure p]
    {ρ : Measure S} [IsProbabilityMeasure ρ]

/-- For a fixed positive horizon, any prior is allowed. Both expectations may be infinite.
`ENNReal.ofReal` takes the positive part when converting the real lower bound. -/
theorem finite_horizon (T : ℝ) (hT : 0 < T)
    (hw : IsBrownianReal (fun t (x : DriverPath) => x.w t) W)
    (M : Γ → Measure (ℝ × ℝ)) (hm : Measurable M) (hn : poisson P M)
    (a : Command S) (ha : Measurable[controls S] (Function.uncurry a))
    (Y : Experiment S Γ → Record) (hy : Measurable Y)
    (hY : counter ((p.prod (W.prod W)).prod (ρ.prod P)) M T a Y) :
    let Q := (p.prod (W.prod W)).prod (ρ.prod P)
    let count := ∫⁻ w, ((Y w).1 : ℝ≥0∞) ∂Q
    count = loss Q T a Y ∧
      ENNReal.ofReal (4*T/3 - 499/200) ≤ count ∧ ENNReal.ofReal (4*T/3 - 5/2) ≤ count := by
  have raw : Hidden.Points.Raw P M := by
    refine ⟨hm, ?_⟩
    intro I _ D hd hb hq hdisj k
    rw [hn I D hd hb hq hdisj k]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Hidden.Points.poisson, Hidden.Points.area, Hidden.ex, div_eq_mul_inv]
    ac_rfl
  have same : position = signal := by
    funext t x
    ext <;> simp [position, signal, scaleCoord, div_eq_mul_inv, mul_comm]
  unfold counter rate at hY
  unfold loss rate
  simp only [same, ← mem_Ioc, ← and_assoc] at hY
  rw [same]
  exact Rescale.finite_horizon (p := p) (ρ := ρ) hw raw hT ha hy hY

def allowed (Q : Measure (Experiment S Γ)) (M : Γ → Measure (ℝ × ℝ)) (T : ℝ)
    (a : Command S) (Y : Experiment S Γ → Record) : Prop :=
  Measurable[controls S] (Function.uncurry a) ∧ Measurable Y ∧
    counter Q M T a Y ∧ loss Q T a Y < ∞

/-- Each pair uses one seed space, seed law, and policy for all horizons.
The product law makes the initial point, both paths, seed, and Poisson driver independent. -/
def total (p : Measure (ℝ × ℝ)) (W : Measure DriverPath) (P : Measure Γ)
    (M : Γ → Measure (ℝ × ℝ)) : Set (ℝ≥0∞ × ℝ≥0∞) :=
  {r | ∃ (B : Type u) (_ : MeasurableSpace B) (σ : Measure B) (a : Command B)
         (Y : ℝ → Experiment B Γ → Record),
    let Q := (p.prod (W.prod W)).prod (σ.prod P)
    IsProbabilityMeasure σ ∧ (∀ T, 0 < T → allowed Q M T a (Y T)) ∧
      r.1 = limsup (fun T => (∫⁻ w, ((Y T w).1 : ℝ≥0∞) ∂Q) / ENNReal.ofReal T) atTop ∧
      r.2 = limsup (fun T => loss Q T a (Y T) / ENNReal.ofReal T) atTop}

/-- For any prior with finite second moment, attainable long-run count rates and
mean squared losses form the same nonempty set. Both infima are at least 4/3. -/
theorem four_thirds (hw : IsBrownianReal (fun t (x : DriverPath) => x.w t) W)
    (M : Γ → Measure (ℝ × ℝ)) (hm : Measurable M) (hn : poisson P M)
    (h₂ : (∫⁻ z, ENNReal.ofReal (z.1^2 + z.2^2) ∂p) < ∞) :
    let V := total.{u} p W P M
    V.Nonempty ∧ Prod.fst '' V = Prod.snd '' V ∧
      ENNReal.ofReal (4/3) ≤ sInf (Prod.fst '' V) ∧
      ENNReal.ofReal (4/3) ≤ sInf (Prod.snd '' V) :=
  Arrival.four_thirds.{u} hw M hm hn h₂

end
end Paper

#print axioms Paper.finite_horizon
#print axioms Paper.four_thirds
#print axioms CountingBounds.Rescale.finite_horizon
#print axioms CountingBounds.Arrival.four_thirds
