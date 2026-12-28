module

public import CountingBounds.Paper.Raw

@[expose] public section

/-!
# From the observed conditional distribution to the weighted endpoint law

Recover the accepted atoms from their time projection, then condition on the
seed and time record. The evidence is positive and finite almost surely even
when the expected number of observations is infinite.
-/

noncomputable section
namespace CountingBounds.Paper
open MeasureTheory ProbabilityTheory Set Hidden Hidden.Points Hidden.Drivers Records
open scoped ENNReal

variable {S Γ : Type*} [MeasurableSpace S] [MeasurableSpace Γ]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Γ} [IsProbabilityMeasure P]
    {W : Measure DriverPath} [IsProbabilityMeasure W] {N : Γ → Measure Plane}
    {T i : ℝ} {y : Plane} {B : S × Record → ℝ → Plane} {Y : Space × S × Γ → Record}

/-- The posterior formula works for an arbitrary prior and any fixed scale. -/
theorem observed_prior {p : Measure Plane} [IsProbabilityMeasure p] (s : ℝ)
    (hw : IsBrownianReal coord W) (hn : Raw P N)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) (hy : Measurable Y)
    (hthin : ∀ᵐ x ∂(source p W).prod (ρ.prod P), Monotone (Y x).2 ∧
      ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 T ∧
        b.2 ∈ Ioc 0 (q (signal b.1 x.1 - B (x.2.1,Y x) b.1))}).map Prod.fst =
          ∑ j, Measure.dirac ((Y x).2 j)) :
    let μ := (source p W).prod (ρ.prod P)
    let obs := fun x : Space × S × Γ => (x.2.1,Y x)
    let post := condDistrib (fun x : Space × S × Γ => signal T x.1) obs μ
    ∀ᵐ d ∂μ.map obs,
      let w := rawWeight (B d) d.2 T
      0 < PairTest.amount (source p W) w ∧
      (post d).map (fun z => Direction.center s (z - B d T)) =
        (ENNReal.ofReal (PairTest.amount (source p W) w))⁻¹ •
          imageLaw (source p W) w (endpoint s (B d T) T) := by
  let Z := planar hw p
  let a := Canonical.policy B ha
  let H : Loop Z a ρ P N T := physicalLoop (p := p) hw hn (A := B) (Y := Y) ⟨ha,hy,hthin⟩
  dsimp only
  filter_upwards [(H.rebase hn).posterior hn.scattered.unit] with d hd
  obtain ⟨hne, hfin, he⟩ := hd
  let w := rawWeight (B d) d.2 T
  let L := Z.like a T
  have hl : Measurable (fun ω => L (d,ω)) := (Z.like_meas a T).comp measurable_prodMk_left
  have hm : PairTest.amount (source p W) w = (Bayes.evidence (source p W) L d).toReal :=
    integral_toReal hl.aemeasurable (ae_lt_top hl hfin.ne)
  let F := fun z : Plane => Direction.center s (z - B d T)
  have hf : Measurable F :=
    (Polar.pack_meas.comp (measurable_id.sub measurable_const)).div_const _
  have hu : (Bayes.unnorm (source p W) (Z.Z T) L d).map F =
      imageLaw (source p W) w (endpoint s (B d T) T) := by
    have hw' : (fun ω => ENNReal.ofReal (w ω)) = fun ω => L (d,ω) :=
      funext (rawWeight_ofReal (a.section d) d.2 T)
    rw [Bayes.unnorm, Measure.map_map hf (Z.eval T), imageLaw, hw']
    rfl
  refine ⟨hm.trans_gt (ENNReal.toReal_pos hne hfin.ne), ?_⟩
  refine (congrArg (fun m : Measure Plane => m.map F) he).trans ?_
  rw [Measure.map_smul _ hf.aemeasurable, hu, hm, ENNReal.ofReal_toReal hfin.ne]

/-- The endpoint in the current probe coordinates for either start law. -/
theorem observed (hw : IsBrownianReal coord W) (hn : Raw P N)
    (ha : Measurable[Canonical.predictable S] (Function.uncurry B)) (hy : Measurable Y)
    (hthin : ∀ᵐ x ∂(model W i y).prod (ρ.prod P), Monotone (Y x).2 ∧
      ((N x.2.2).restrict {b | b.1 ∈ Ioc 0 T ∧
        b.2 ∈ Ioc 0 (q (signal b.1 x.1 - B (x.2.1,Y x) b.1))}).map Prod.fst =
          ∑ j, Measure.dirac ((Y x).2 j)) :
    let μ := (model W i y).prod (ρ.prod P)
    let obs := fun x : Space × S × Γ => (x.2.1,Y x)
    let post := condDistrib (fun x : Space × S × Γ => signal T x.1) obs μ
    ∀ᵐ d ∂μ.map obs,
      let w := rawWeight (B d) d.2 T
      0 < PairTest.amount (model W i y) w ∧
      (post d).map (fun z => Direction.center (v i T) (z - B d T)) =
        (ENNReal.ofReal (PairTest.amount (model W i y) w))⁻¹ •
          imageLaw (model W i y) w (endpoint (v i T) (B d T) T) :=
  observed_prior (p := Direction.originLaw W i y) (v i T) hw hn ha hy hthin

end CountingBounds.Paper
end
