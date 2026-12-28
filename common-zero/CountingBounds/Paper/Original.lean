module

public import CountingBounds.Paper.Window

@[expose] public section

/-!
# The original counting experiment

The uniform limit permits a new seed space, seed law and command at
each horizon. In the long-run infimum the seed and rule are fixed
before taking the limit. The two statements use different quantifiers.
-/

noncomputable section
namespace CountingBounds.Paper
open Set Real MeasureTheory Hidden Hidden.Points Hidden.Drivers ProbabilityTheory Records
open Early Filter
open Trim (trialLaw)
open scoped ENNReal

universe u v₁
variable {S : Type*} [MeasurableSpace S] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {T : ℝ} {B : S × Record → ℝ → Plane}
    {W : Measure DriverPath} [IsProbabilityMeasure W] {y : Plane}
    {Γ : Type v₁} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Space × S × Γ → Record}
    {p : Measure Plane} [IsProbabilityMeasure p]

/-- Both finite-window bounds hold, including at infinite expected cost. -/
theorem window_bounds (hw : IsBrownianReal coord W) (hn : Raw P N) (ht : 0 < T)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) (hy : Measurable Y)
    (hthin : ∀ᵐ x ∂(p.prod (W.prod W)).prod (ρ.prod P), Monotone (Y x).2 ∧
      ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 T ∧
        b.2 ∈ Ioc 0 (q (signal b.1 x.1 - B (x.2.1,Y x) b.1))}).map Prod.fst =
          ∑ j, Measure.dirac ((Y x).2 j)) :
    let μ := (p.prod (W.prod W)).prod (ρ.prod P)
    let M := ∫⁻ x, ((Y x).1 : ℝ≥0∞) ∂μ
    M = (∫⁻ x, ∫⁻ t in Ioc 0 T,
      ENNReal.ofReal (q (signal t x.1 - B (x.2.1,Y x) t)) ∂volume ∂μ) ∧
    ENNReal.ofReal (lower T) ≤ M ∧ ENNReal.ofReal (log (cosh T)) ≤ M := by
  obtain ⟨he,hl⟩ := finite_horizon hw hn ht ha hy hthin
  refine ⟨he,hl,?_⟩
  by_cases hf : cost (trialLaw (source p W) ρ P) Y = ∞
  · exact le_top.trans_eq hf.symm
  have h : allowed (trialLaw (source p W) ρ P) N T B Y := ⟨ha,hy,hthin,hf⟩
  apply Arrival.lift_position h
  intro u hu
  rw [← Direction.fixed_start W] at hu ⊢
  exact point_baseline hw hn ht.le (counted_of_allowed hu)

/-- The horizon can change all choices on the observer's side. -/
theorem uniform_rate (hw : IsBrownianReal coord W) (hn : Raw P N)
    {I : ℝ → Type u} [∀ t, MeasurableSpace (I t)]
    (σ : ∀ t, Measure (I t)) [∀ t, IsProbabilityMeasure (σ t)]
    (a : ∀ t, I t × Record → ℝ → Plane) (R : ∀ t, Space × I t × Γ → Record)
    (ha : ∀ t, 0 < t → Measurable[Canonical.predictable (I t)] (Function.uncurry (a t)))
    (hy : ∀ t, 0 < t → Measurable (R t))
    (hthin : ∀ t, 0 < t → ∀ᵐ x ∂(p.prod (W.prod W)).prod ((σ t).prod P), Monotone (R t x).2 ∧
      ((N x.2.2).restrict {d | d.1 ∈ Ioc 0 t ∧
        d.2 ∈ Ioc 0 (q (signal d.1 x.1 - a t (x.2.1,R t x) d.1))}).map Prod.fst =
          ∑ j, Measure.dirac ((R t x).2 j)) :
    ENNReal.ofReal b ≤ liminf (fun t => (∫⁻ x, ((R t x).1 : ℝ≥0∞)
      ∂(p.prod (W.prod W)).prod ((σ t).prod P)) / ENNReal.ofReal t) atTop :=
  uniform (C := fun t => cost (trialLaw (source p W) (σ t) P) (R t))
    fun t ht => (finite_horizon hw hn ht (ha t ht) (hy t ht) (hthin t ht)).2

omit [IsProbabilityMeasure P] in
theorem raw_poisson
    (N : Γ → Measure (ℝ × ℝ)) (readN : Measurable N)
    (poisson : ∀ (ι : Type) [Fintype ι] (D : ι → Set (ℝ × ℝ)),
      (∀ i, MeasurableSet (D i)) → (∀ i, Bornology.IsBounded (D i)) →
      (∀ i, D i ⊆ Ioi 0 ×ˢ Ioi 0) → Pairwise (Function.onFun Disjoint D) →
      ∀ k : ι → ℕ, P {ω | ∀ i, N ω (D i) = k i} =
        ∏ i, let a := (volume.prod volume) (D i)
             ENNReal.ofReal (Real.exp (-a.toReal)) * a ^ k i / (k i).factorial) :
    Raw P N := by
  refine ⟨readN,?_⟩
  intro ι _ D hm hb hq hd k
  rw [poisson ι D hm hb hq hd k]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Points.poisson,Points.area,ex,div_eq_mul_inv]
  ac_rfl

/-- B.PAPER with the probability law and the original two objectives.
The second moment is used only to witness nonemptiness. -/
theorem long_run (brownian : IsBrownianReal (fun t (w : DriverPath) => w.w t) W)
    (N : Γ → Measure (ℝ × ℝ)) (readN : Measurable N)
    (poisson : ∀ (ι : Type) [Fintype ι] (D : ι → Set (ℝ × ℝ)),
      (∀ i, MeasurableSet (D i)) → (∀ i, Bornology.IsBounded (D i)) →
      (∀ i, D i ⊆ Ioi 0 ×ˢ Ioi 0) → Pairwise (Function.onFun Disjoint D) →
      ∀ k : ι → ℕ, P {ω | ∀ i, N ω (D i) = k i} =
        ∏ i, let a := (volume.prod volume) (D i)
             ENNReal.ofReal (Real.exp (-a.toReal)) * a ^ k i / (k i).factorial)
    (moment : (∫⁻ z, ENNReal.ofReal (z.1^2+z.2^2) ∂p) < ∞) :
    let z := Arrival.outcomes.{u} p W P N
    z.Nonempty ∧ Prod.fst '' z = Prod.snd '' z ∧
      ENNReal.ofReal b ≤ sInf (Prod.fst '' z) ∧
      ENNReal.ofReal b ≤ sInf (Prod.snd '' z) := by
  have hn := raw_poisson N readN poisson
  refine objectives.{u} brownian hn moment.ne ?_
  intro S m σ hσ C R t ht hr
  exact all_priors brownian hn ht.le ((Arrival.reads_check hn).mp hr).1

end CountingBounds.Paper
end
