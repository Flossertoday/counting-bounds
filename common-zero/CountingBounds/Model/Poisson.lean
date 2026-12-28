module

public import CountingBounds.Model.Signal
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

@[expose] public section

/-!
# Finite configurations, with no conditioning on the observed process

A product of counting measures sums over all ordered selections. A test
vanishing on the diagonals only sees injections. Under independent sampling
every injection has the same integral as the front coordinates.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set

abbrev Tuple (m : ℕ) := Fin m → Plane

def atoms {m : ℕ} (z : Tuple m) : Measure Plane := ∑ i, Measure.dirac (z i)

instance {m : ℕ} (z : Tuple m) : IsFiniteMeasure (atoms z) := by
  unfold atoms; infer_instance

@[simp] theorem atoms_mass {m : ℕ} (z : Tuple m) : atoms z univ = m := by
  simp [atoms]

theorem atoms_apply {m : ℕ} (z : Tuple m) (S : Set Plane) :
    atoms z S = ∑ i, S.indicator (fun _ => (1:ℝ≥0∞)) (z i) := by
  simp [atoms, Measure.dirac_apply]; rfl

theorem atom_single {m : ℕ} {z : Tuple m} (hz : Function.Injective z) (i : Fin m) :
    atoms z {z i} = 1 := by
  classical
  rw [atoms_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    exact indicator_of_notMem (by simpa using (mt (@hz j i) h)) _
  · simp

theorem atoms_perm {m : ℕ} (z : Tuple m) (e : Equiv.Perm (Fin m)) :
    atoms (z ∘ e) = atoms z := Equiv.sum_comp e (fun j => Measure.dirac (z j))

theorem atoms_append {n m : ℕ} (x : Tuple n) (y : Tuple m) :
    atoms (Fin.append x y) = atoms x + atoms y := by
  unfold atoms
  rw [Fin.sum_univ_add]
  simp

abbrev iid (ν : Measure Plane) (m : ℕ) := Measure.pi (fun _ : Fin m => ν)

theorem iid_atoms {m : ℕ} (z : Tuple m) (n : ℕ) :
    iid (atoms z) n = ∑ i : Fin n → Fin m, Measure.dirac (z ∘ i) := by
  classical
  apply Measure.pi_eq
  intro s _
  rw [_root_.sum_apply]
  simp_rw [atoms_apply, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.dirac_apply]
  by_cases h : ∀ j, z (i j) ∈ s j
  · rw [indicator_of_mem (by simpa [Set.mem_pi] using h)]
    simp [h]
  · rw [indicator_of_notMem (by simpa [Set.mem_pi] using h)]
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)).symm

theorem select_atoms {m n : ℕ} (z : Tuple m) (H : Tuple n → ℝ≥0∞)
    (off : ∀ x, ¬Function.Injective x → H x = 0) :
    (∫⁻ x, H x ∂iid (atoms z) n) = ∑ i : Fin n ↪ Fin m, H (z ∘ i) := by
  rw [iid_atoms, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac]
  symm
  refine Fintype.sum_of_injective (fun i : Fin n ↪ Fin m => (i : Fin n → Fin m))
    (fun _ _ he => DFunLike.ext' he) _ (fun j => H (z ∘ j)) ?_ (fun _ => rfl)
  intro i hi
  exact off _ fun h => hi ⟨⟨i,h.of_comp⟩,rfl⟩

theorem iid_relabel {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ν : Measure Plane) [SigmaFinite ν] (H : (ι → Plane) → ℝ≥0∞) :
    (∫⁻ z, H (z ∘ e) ∂Measure.pi (fun _ : κ => ν)) =
      ∫⁻ z, H z ∂Measure.pi (fun _ : ι => ν) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => Plane) e
  have h := (measurePreserving_piCongrLeft (fun _ => ν) e).symm
  exact h.lintegral_comp_emb E.symm.measurableEmbedding H

theorem iid_split {n m : ℕ} (ν : Measure Plane) [SigmaFinite ν]
    (H : Tuple (n+m) → ℝ≥0∞) (hm : Measurable H) :
    (∫⁻ z, H z ∂iid ν (n+m)) =
      ∫⁻ x, ∫⁻ y, H (Fin.append x y) ∂iid ν m ∂iid ν n := by
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => Plane)
  let P := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+m) => Plane) e
  have h := (measurePreserving_piCongrLeft (fun _ => ν) e).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m => ν))
  have he (z : Tuple n × Tuple m) : P (E.symm z) = Fin.append z.1 z.2 := by
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    unfold P
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    cases i with
    | inl i => rw [show e (Sum.inl i) = Fin.castAdd m i from rfl, Fin.append_left]; rfl
    | inr i => rw [show e (Sum.inr i) = Fin.natAdd n i from rfl, Fin.append_right]; rfl
  rw [← h.lintegral_comp hm, lintegral_prod (fun z => H ((P ∘ E.symm) z)) (hm.comp h.measurable).aemeasurable]
  change (∫⁻ x, ∫⁻ y, H (P (E.symm (x,y))) ∂iid ν m ∂iid ν n) = _
  simp_rw [he]

theorem iid_selection {n m : ℕ} (ν : Measure Plane) [SigmaFinite ν]
    (G : Tuple n → Measure Plane → ℝ≥0∞)
    (hm : ∀ i : Fin n ↪ Fin (n+m),
      Measurable (fun z : Tuple (n+m) => G (z ∘ i) (atoms z)))
    (i : Fin n ↪ Fin (n+m)) :
    (∫⁻ z, G (z ∘ i) (atoms z) ∂iid ν (n+m)) =
      ∫⁻ x, ∫⁻ y, G x (atoms x + atoms y) ∂iid ν m ∂iid ν n := by
  let j : Fin n ↪ Fin (n+m) := Fin.castAddEmb m
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair j i j.injective i.injective
  have h := iid_relabel e ν (fun z => G (z ∘ j) (atoms z))
  have hji : e ∘ j = i := funext he
  simp only [atoms_perm, Function.comp_assoc, hji] at h
  rw [h, iid_split ν _ (hm j)]
  have heq (x : Tuple n) (y : Tuple m) : Fin.append x y ∘ j = x := by
    ext1 k
    exact Fin.append_left _ _ _
  simp_rw [heq, atoms_append]

end Points

end CountingBounds.Hidden
end

/-!
# Integer counts on a countable family force finite configurations
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

/-- Numerical coding permits multiplicities and uses no assumption about
coordinates of the point process being distinct. -/
def ray (r : ℝ) : Set Plane := embeddingReal Plane ⁻¹' Iic r

theorem ray_meas (r : ℝ) : MeasurableSet (ray r) :=
  measurable_embeddingReal Plane measurableSet_Iic

theorem ray_mono : Monotone ray := fun _ _ h => preimage_mono (Iic_subset_Iic.mpr h)

theorem rank_test {n : ℕ} {z : Tuple n} (h : Monotone (embeddingReal Plane ∘ z))
    (i : Fin n) (r : ℝ) :
    embeddingReal Plane (z i) ≤ r ↔ (i.val:ℝ≥0∞) < atoms z (ray r) := by
  rw [atoms_apply]
  simp_rw [indicator_apply]
  rw [Finset.sum_boole,Nat.cast_lt]
  constructor
  · intro he
    have hi : Finset.Iic i ⊆ Finset.univ.filter (fun j => z j ∈ ray r) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h (Finset.mem_Iic.mp hj)).trans he⟩
    have hk := Finset.card_le_card hi
    rw [Fin.card_Iic] at hk
    exact hk
  · intro hi
    by_contra! he
    have hj : Finset.univ.filter (fun j => z j ∈ ray r) ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hj'
      exact he.not_ge ((h hj').trans (Finset.mem_filter.mp hj).2)
    have hk := Finset.card_le_card hj
    rw [Fin.card_Iio] at hk
    exact hi.not_ge hk

abbrev Listed (μ : Measure Plane) := ∃ (n : ℕ) (z : Tuple n), μ = atoms z

theorem Listed.add {μ ν : Measure Plane} (h : Listed μ) (g : Listed ν) :
    Listed (μ + ν) := by
  obtain ⟨n,x,rfl⟩ := h
  obtain ⟨m,y,rfl⟩ := g
  exact ⟨_,Fin.append x y,(atoms_append x y).symm⟩

theorem Listed.restrict {μ : Measure Plane} (h : Listed μ) {D : Set Plane}
    (_hm : MeasurableSet D) : Listed (μ.restrict D) := by
  obtain ⟨n,z,rfl⟩ := h
  let s := Finset.univ.filter (fun i => z i ∈ D)
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨_,fun j => z (e j),?_⟩
  ext U hu
  rw [Measure.restrict_apply hu,atoms_apply,atoms_apply]
  rw [show (∑ i, (U ∩ D).indicator (fun _ => (1:ℝ≥0∞)) (z i)) =
      ∑ i ∈ s, U.indicator (fun _ => (1:ℝ≥0∞)) (z i) by
        unfold s
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : z i ∈ D <;> simp [indicator_apply,h]]
  rw [← Finset.sum_attach s (fun i => U.indicator (fun _ => (1:ℝ≥0∞)) (z i))]
  exact (Equiv.sum_comp e (fun i => U.indicator (fun _ => (1:ℝ≥0∞)) (z i))).symm

theorem fixed_code (x y : Plane)
    (h : ∀ r : ℚ, x ∈ ray r ↔ y ∈ ray r) : x = y := by
  apply (measurableEmbedding_embeddingReal Plane).injective
  apply le_antisymm
  · by_contra! he
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn he
    exact hr'.not_ge ((h r).mpr hr.le)
  · by_contra! he
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn he
    exact hr'.not_ge ((h r).mp hr.le)

theorem single_site (μ : Measure Plane) {n : ℕ} (hn : 0 < n) (hm : μ univ = n)
    (h : ∀ r : ℚ, μ (ray r) = 0 ∨ μ (ray r) = n) : Listed μ := by
  have : NeZero μ := ⟨fun he => by rw [he,FunLike.coe_zero,Pi.zero_apply] at hm; exact (by positivity : (n:ℝ≥0∞) ≠ 0) hm.symm⟩
  have ha : ∀ᵐ x ∂μ, ∀ r : ℚ, x ∈ ray r ↔ μ (ray r) ≠ 0 := by
    apply ae_all_iff.mpr
    intro r
    rcases h r with he|he
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with x hx
      simp [he,hx]
    · have hz : μ (ray r)ᶜ = 0 := by
        rw [measure_compl (ray_meas _) (he ▸ ENNReal.natCast_ne_top _),he,hm,tsub_self]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
      simp [he,hn.ne',notMem_compl_iff.mp hx]
  obtain ⟨x,hx⟩ := ha.exists
  have hc : ∀ᵐ y ∂μ, y ∈ ({x} : Set Plane) :=
    ha.mono fun y hy => fixed_code _ _ (fun r => (hy r).trans (hx r).symm)
  have ht := Measure.restrict_eq_self_of_ae_mem hc
  have hs : μ {x} = n := by rw [← hm,← ht,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Measure.restrict_apply (measurableSet_singleton _), inter_self]
  rw [Measure.restrict_singleton,hs] at ht
  refine ⟨n, fun _ => x, ?_⟩
  simpa [atoms,Nat.cast_smul_eq_nsmul] using ht.symm

theorem integer_rays (μ : Measure Plane) (n : ℕ) (hm : μ univ = n)
    (h : ∀ r : ℚ, ∃ k : ℕ, μ (ray r) = k) : Listed μ := by
  induction n using Nat.strong_induction_on generalizing μ with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with hz|hn
    · subst n
      rw [Nat.cast_zero, Measure.measure_univ_eq_zero] at hm
      exact ⟨0,0,by simp [atoms,hm]⟩
    by_cases he : ∀ r : ℚ, μ (ray r) = 0 ∨ μ (ray r) = n
    · exact single_site μ hn hm he
    push Not at he
    obtain ⟨r,hr,hr'⟩ := he
    obtain ⟨k,hk⟩ := h r
    have hk' : k < n := by
      have hi := (measure_mono (subset_univ (ray r)) (μ := μ)).trans_eq hm
      rw [hk] at hi hr'
      exact Nat.cast_lt.mp (lt_of_le_of_ne hi hr')
    have hp : 0 < k := by by_contra! hz; simp [hk,Nat.eq_zero_of_le_zero hz] at hr
    have hf : μ (ray r) ≠ ∞ := hk ▸ ENNReal.natCast_ne_top _
    have h₁ : Listed (μ.restrict (ray r)) := by
      apply ih k hk' _ (by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,hk])
      intro s
      rw [Measure.restrict_apply (ray_meas _)]
      rcases le_total (s:ℝ) (r:ℝ) with hsr|hrs
      · rw [inter_eq_left.mpr (ray_mono hsr)]
        exact h s
      · rw [inter_eq_right.mpr (ray_mono hrs)]
        exact h r
    have h₂ : Listed (μ.restrict (ray r)ᶜ) := by
      apply ih (n-k) (by omega) _ (by
        rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,measure_compl (ray_meas _) hf,
          hk,hm,ENNReal.natCast_sub])
      intro s
      rw [Measure.restrict_apply (ray_meas _),← sdiff_eq]
      rcases le_total (s:ℝ) (r:ℝ) with hsr|hrs
      · exact ⟨0, by rw [sdiff_eq_empty.mpr (ray_mono hsr),
          measure_empty,Nat.cast_zero]⟩
      · obtain ⟨l,hl⟩ := h s
        exact ⟨l-k, by rw [measure_sdiff (ray_mono hrs)
          (ray_meas _).nullMeasurableSet hf,hl,hk,ENNReal.natCast_sub]⟩
    have out := h₁.add h₂
    rwa [Measure.restrict_add_restrict_compl (ray_meas _)] at out

end Points

end CountingBounds.Hidden
end

/-!
# The primitive Poisson law and extraction of ordered points

On each bounded window D the number is Poisson(|D|). Conditional on the
number, the unordered points are independent uniform samples. The definition
combines the two factors, so there is no division by |D| when it is zero.
No graph, feedback, survival probability, or posterior occurs in the law.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set

def coeff (ν : Measure Plane) (m : ℕ) :=
  ENNReal.ofReal (Real.exp (-(ν univ).toReal) / m.factorial)

def average (ν : Measure Plane) (F : Measure Plane → ℝ≥0∞) :=
  ∑' m, coeff ν m * ∫⁻ z, F (atoms z) ∂iid ν m

def area : Measure Plane := volume.prod volume

/-- Points outside the positive quadrant cannot be observed. -/
def quadrant : Set Plane := Ioi 0 ×ˢ Ioi 0

/-- A unit Poisson random measure by its unlabelled finite-window laws.
Functions on finite configurations are measurable if their pullbacks to
each finite tuple space are measurable. -/
structure UnitPoisson {Γ : Type*} [MeasurableSpace Γ] (P : Measure Γ)
    (N : Γ → Measure Plane) : Prop where
  law : ∀ D : Set Plane, MeasurableSet D → Bornology.IsBounded D → D ⊆ quadrant →
    ∀ F : Measure Plane → ℝ≥0∞, (∀ m : ℕ, Measurable (fun z : Tuple m => F (atoms z))) →
      Measurable (fun u => F ((N u).restrict D)) ∧
      (∫⁻ u, F ((N u).restrict D) ∂P) = average (area.restrict D) F

theorem coeff_cancel (ν : Measure Plane) (n m : ℕ) :
    coeff ν (n+m) * ((n+m).descFactorial n : ℝ≥0∞) = coeff ν m := by
  have he := Nat.factorial_mul_descFactorial (Nat.le_add_right n m)
  rw [Nat.add_sub_cancel_left] at he
  have hc : (m.factorial:ℝ) * ((n+m).descFactorial n:ℝ) = (↑(n+m).factorial:ℝ) := by
    exact_mod_cast he
  unfold coeff
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hm : (0:ℝ) < m.factorial := by positivity
  have hs : (0:ℝ) < (↑(n+m).factorial:ℝ) := by positivity
  field_simp
  linear_combination hc

variable {n : ℕ} (G : Tuple n → Measure Plane → ℝ≥0∞)

def select (ν : Measure Plane) : ℝ≥0∞ := ∫⁻ x, G x ν ∂iid ν n

theorem selected_measurable
    (hm : ∀ m, Measurable (fun p : Tuple n × Tuple m => G p.1 (atoms p.2)))
    (off : ∀ x ν, ¬Function.Injective x → G x ν = 0) (m : ℕ) :
    Measurable (fun z : Tuple m => select G (atoms z)) := by
  unfold select
  simp_rw [fun z : Tuple m => select_atoms z (fun x => G x (atoms z))
    (fun x => off x (atoms z))]
  apply Finset.measurable_fun_sum
  intro i _
  have hi : Measurable (fun z : Tuple m => (z ∘ i, z)) := by
    exact (Measurable.of_eval fun j => measurable_pi_apply (i j)).prodMk measurable_id
  exact (hm m).comp hi

theorem front_block (ν : Measure Plane) [IsFiniteMeasure ν]
    (hm : ∀ m, Measurable (fun p : Tuple n × Tuple m => G p.1 (atoms p.2)))
    (off : ∀ x M, ¬Function.Injective x → G x M = 0) (m : ℕ) :
    coeff ν (n+m) * (∫⁻ z, select G (atoms z) ∂iid ν (n+m)) =
      coeff ν m * ∫⁻ x, ∫⁻ y, G x (atoms x + atoms y) ∂iid ν m ∂iid ν n := by
  have h (i : Fin n ↪ Fin (n+m)) :
      Measurable (fun z : Tuple (n+m) => G (z ∘ i) (atoms z)) :=
    (hm (n+m)).comp (show Measurable (fun z : Tuple (n+m) => (z ∘ i,z)) from
      (Measurable.of_eval fun j => measurable_pi_apply (i j)).prodMk measurable_id)
  unfold select
  simp_rw [fun z : Tuple (n+m) => select_atoms z (fun x => G x (atoms z))
    (fun x => off x (atoms z))]
  rw [lintegral_finsetSum _ (f := fun (i : Fin n ↪ Fin (n+m)) z => G (z ∘ i) (atoms z))
    (fun i _ => h i)]
  simp_rw [iid_selection ν G h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, coeff_cancel]

theorem extraction (ν : Measure Plane) [IsFiniteMeasure ν]
    (hm : ∀ m, Measurable (fun p : Tuple n × Tuple m => G p.1 (atoms p.2)))
    (off : ∀ x M, ¬Function.Injective x → G x M = 0) :
    average ν (select G) = ∫⁻ x, average ν (fun M => G x (atoms x + M)) ∂iid ν n := by
  let term := fun m => coeff ν m * (∫⁻ z, select G (atoms z) ∂iid ν m)
  have inj : Function.Injective (fun m : ℕ => n+m) := fun _ _ h => Nat.add_left_cancel h
  have support : Function.support term ⊆ Set.range (fun m : ℕ => n+m) := by
    intro k hk
    by_cases h : n ≤ k
    · exact ⟨k-n,Nat.add_sub_of_le h⟩
    have he : IsEmpty (Fin n ↪ Fin k) :=
      ⟨fun e => h (by simpa using Fintype.card_le_of_injective e e.injective)⟩
    have hz (z : Tuple k) : select G (atoms z) = 0 := by
      unfold select
      rw [select_atoms z _ (fun x => off x _)]
      simp
    exact (hk (by simp [term,hz])).elim
  have hmeas (m : ℕ) : Measurable
      (fun p : Tuple n × Tuple m => G p.1 (atoms p.1 + atoms p.2)) := by
    have hap : Measurable (fun p : Tuple n × Tuple m => Fin.append p.1 p.2) := by
      apply Measurable.of_eval
      intro i
      obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ _).surjective i
      cases i <;> simp <;> fun_prop
    simp_rw [← atoms_append]
    exact (hm _).comp (measurable_fst.prodMk hap)
  have hmeas' (m : ℕ) : Measurable (fun x => coeff ν m *
      ∫⁻ y, G x (atoms x + atoms y) ∂iid ν m) :=
    measurable_const.mul (Measurable.lintegral_prod_right
      (f := fun x y => G x (atoms x + atoms y)) (hmeas m))
  unfold average
  rw [← inj.tsum_eq support, lintegral_tsum (fun m => (hmeas' m).aemeasurable)]
  apply tsum_congr
  intro m
  unfold term
  rw [front_block G ν hm off, lintegral_const_mul' (coeff ν m) _ ENNReal.ofReal_ne_top]

/-- Void probabilities follow by summing the independent samples that
all miss the specified set. -/
theorem void (ν : Measure Plane) [IsFiniteMeasure ν] {S : Set Plane}
    (hs : MeasurableSet S) (c : ℝ≥0∞) :
    average ν (fun M => if M S = 0 then c else 0) = c * ex (-(ν S).toReal) := by
  classical
  have avoid (m : ℕ) :
      (∫⁻ z, (if atoms z S = 0 then c else 0) ∂iid ν m) = c * ν Sᶜ ^ m := by
    have eq : (fun z : Tuple m => if atoms z S = 0 then c else 0) =
        (univ.pi (fun _ : Fin m => Sᶜ)).indicator (fun _ => c) := by
      ext1 z
      have h : atoms z S = 0 ↔ ∀ i, z i ∉ S := by
        simp [atoms_apply, Set.indicator_apply]
      simp only [Set.indicator_apply, h, Set.mem_univ_pi, Set.mem_compl_iff]
    rw [eq, lintegral_indicator_const (MeasurableSet.univ_pi fun _ => hs.compl),
      Measure.pi_pi]
    simp
  have hex := NormedSpace.expSeries_div_hasSum_exp (ν Sᶜ).toReal
  rw [← Real.exp_eq_exp_ℝ] at hex
  have he : -(ν S).toReal = -(ν univ).toReal + (ν Sᶜ).toReal := by
    rw [← measure_add_measure_compl hs, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  unfold average
  simp_rw [avoid]
  rw [he, ex_add, show ex (ν Sᶜ).toReal = ENNReal.ofReal (Real.exp (ν Sᶜ).toReal) from rfl, ← hex.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hex.summable,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro m
  unfold coeff ex
  rw [show Real.exp (-(ν univ).toReal) / (m.factorial:ℝ) =
       Real.exp (-(ν univ).toReal) * (1 / m.factorial) by ring,
    show (ν Sᶜ).toReal ^ m / m.factorial = (ν Sᶜ).toReal ^ m * (1 / m.factorial) by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  ac_rfl

end Points

end CountingBounds.Hidden
end

/-!
# Pathwise thinning and the first possible disagreement

Fix the signal and independent seed. The acceptance set for a proposed
record may depend on the record, but membership at time u uses only the
strict past. Two finite solutions driven by the same raw points must agree.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set

abbrev Gate := Record → Set Plane

def times {n : ℕ} (z : Tuple n) := fun i => (z i).1

def record {n : ℕ} (z : Tuple n) : Record := ⟨n,times z⟩

def Past (r r' : Record) (t : ℝ) : Prop :=
  ∀ u, u < t → (u ∈ range r.2 ↔ u ∈ range r'.2)

def Causal (A : Gate) : Prop :=
  ∀ (r r' : Record) (p : Plane), Past r r' p.1 → (p ∈ A r ↔ p ∈ A r')

def IsRecord {n : ℕ} (T : ℝ) (A : Gate) (N : Measure Plane) (z : Tuple n) : Prop :=
  Ordered 0 T (times z) ∧ N.restrict (A (record z)) = atoms z

theorem times_injective {n : ℕ} {z : Tuple n} (h : StrictMono (times z)) :
    Function.Injective z := h.injective.of_comp

theorem in_atoms {n : ℕ} {z : Tuple n} (hz : Function.Injective z) (p : Plane) :
    atoms z {p} ≠ 0 ↔ p ∈ range z := by
  constructor
  · intro h
    by_contra he
    apply h
    rw [atoms_apply]
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => he ⟨i,hi⟩) _
  · rintro ⟨i,rfl⟩
    rw [atom_single hz]
    exact one_ne_zero

theorem points_under {n : ℕ} {z : Tuple n} {S : Set Plane} {N : Measure Plane}
    (hz : Function.Injective z) (h : N.restrict S = atoms z) (p : Plane) :
    p ∈ range z ↔ p ∈ S ∧ N {p} ≠ 0 := by
  rw [← in_atoms hz, ← h, Measure.restrict_apply (measurableSet_singleton p)]
  by_cases hp : p ∈ S <;> simp [hp]

theorem restrict_atoms {n : ℕ} {z : Tuple n} {S : Set Plane} (h : ∀ i, z i ∈ S) :
    (atoms z).restrict S = atoms z := by
  apply Measure.ext
  intro D hD
  rw [Measure.restrict_apply hD, atoms_apply, atoms_apply]
  apply Finset.sum_congr rfl
  intro i _
  classical
  simp [Set.indicator_apply,h]

theorem match_iff {n : ℕ} {z : Tuple n} (hz : Function.Injective z)
    (N : Measure Plane) (S : Set Plane) :
    N.restrict S = atoms z ↔
      (∀ i, z i ∈ S) ∧ N S = n ∧ ∀ i, N {z i} = 1 := by
  constructor
  · intro he
    have incl (i : Fin n) := ((points_under hz he _).mp (mem_range_self i)).1
    refine ⟨incl, by rw [← Measure.restrict_apply_univ S, he, atoms_mass], ?_⟩
    intro i
    have h := atom_single hz i
    rw [← he, Measure.restrict_apply (measurableSet_singleton _),
      Set.singleton_inter_of_mem (incl i)] at h
    exact h
  · rintro ⟨hin,hm,hu⟩
    symm
    apply Measure.eq_of_le_of_measure_univ_eq _ (by rw [atoms_mass, Measure.restrict_apply_univ, hm])
    apply Measure.le_iff.mpr
    intro D hD
    let U := fun i => D ∩ {z i}
    have hU : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) U := by
      intro i _ j _ hij
      exact Set.disjoint_left.mpr fun _ hi hj => hij (hz (hi.2.symm.trans hj.2))
    have hme (i) (_ : i ∈ Finset.univ) : MeasurableSet (U i) :=
      hD.inter (measurableSet_singleton _)
    rw [Measure.restrict_apply hD, atoms_apply]
    calc
      _ = ∑ i, N (U i) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold U
        by_cases h : z i ∈ D
        · rw [Set.inter_singleton_of_mem h, indicator_of_mem h, hu]
        · rw [Set.inter_singleton_eq_empty.mpr h, indicator_of_notMem h, measure_empty]
      _ ≤ _ := by
        rw [← measure_biUnion_finset hU hme]
        apply measure_mono
        simp only [Set.iUnion_subset_iff]
        exact fun i _ _ hx => ⟨hx.1, hx.2.symm ▸ hin i⟩

variable {n m : ℕ} {T : ℝ} {A : Gate} {N : Measure Plane} {z : Tuple n} {y : Tuple m}

theorem IsRecord.accepted (h : IsRecord T A N z) (i : Fin n) :
    z i ∈ A (record z) :=
  ((match_iff (times_injective h.1.1) N _).mp h.2).1 i

theorem IsRecord.unit (h : IsRecord T A N z) (i : Fin n) :
    N {z i} = 1 :=
  ((match_iff (times_injective h.1.1) N _).mp h.2).2.2 i

theorem IsRecord.time_iff (h : IsRecord T A N z) (t : ℝ) :
    t ∈ range (times z) ↔ ∃ p : Plane, p.1 = t ∧ p ∈ A (record z) ∧ N {p} ≠ 0 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨z i,rfl,h.accepted i, by rw [h.unit]; exact one_ne_zero⟩
  · rintro ⟨p,hp,ha,hn⟩
    obtain ⟨i,rfl⟩ := (points_under (times_injective h.1.1) h.2 p).mpr ⟨ha,hn⟩
    exact ⟨i,hp⟩

theorem same_times (hc : Causal A) (h : IsRecord T A N z) (g : IsRecord T A N y) :
    range (times z) = range (times y) := by
  classical
  let bad := {t | ¬ (t ∈ range (times z) ↔ t ∈ range (times y))}
  have hf : bad.Finite := ((finite_range (times z)).union (finite_range (times y))).subset
    (by intro t ht; by_contra he; exact ht (by simp only [mem_union, not_or] at he; simp [he]))
  ext t
  by_contra ht
  obtain ⟨u,hu,hmin⟩ := hf.toFinset.exists_min_image id ⟨t,hf.mem_toFinset.mpr ht⟩
  rw [hf.mem_toFinset] at hu
  apply hu
  have past : Past (record z) (record y) u := by
    intro s hs
    by_contra hh
    exact hs.not_ge (hmin s (hf.mem_toFinset.mpr hh))
  rw [h.time_iff,g.time_iff]
  apply exists_congr
  intro p
  exact and_congr_right fun hp => and_congr_left' (hc _ _ p (hp.symm ▸ past))

theorem same_record (hc : Causal A) (h : IsRecord T A N z) (g : IsRecord T A N y) :
    record z = record y := by
  have he := same_times hc h g
  have hm : n = m := by
    have h₁ := Set.ncard_range_of_injective h.1.1.injective
    have h₂ := Set.ncard_range_of_injective g.1.1.injective
    rw [he] at h₁
    simpa using h₁.symm.trans h₂
  subst m
  exact congrArg (Sigma.mk n) ((h.1.1.range_inj_of_wellFoundedLT g.1.1).mp he)

theorem unique (hc : Causal A) {x : Tuple n} (h : IsRecord T A N z)
    (g : IsRecord T A N x) : z = x := by
  have ht := (h.1.1.range_inj_of_wellFoundedLT g.1.1).mp (same_times hc h g)
  have he : atoms z = atoms x := by
    rw [← h.2, ← g.2, same_record hc h g]
  funext i
  have hp := atom_single (times_injective h.1.1) i
  rw [he] at hp
  obtain ⟨j,hj⟩ := (in_atoms (times_injective g.1.1) (z i)).mp (hp.symm ▸ one_ne_zero)
  have hij : i = j := g.1.1.injective (by rw [← congrFun ht i]; exact congrArg Prod.fst hj.symm)
  rwa [← hij, eq_comm] at hj

end Points

end CountingBounds.Hidden
end

/-!
# The ordered density within a bounded Poisson window

Test an arbitrary proposed tuple against the entire raw configuration.
If it is a solution, that tuple has counting-measure product mass one.
After extracting it, the remaining Poisson points must avoid its graph.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

def GateBorel (A : Gate) : Prop :=
  ∀ n : ℕ, Measurable (fun p : (Fin n → ℝ) × Plane => p.2 ∈ A ⟨n,p.1⟩)

variable {T : ℝ} {A : Gate} {n m : ℕ}

theorem GateBorel.section_meas (hm : GateBorel A) (r : Record) :
    MeasurableSet (A r) := by
  obtain ⟨n,τ⟩ := r
  exact ((hm n).comp (measurable_const.prodMk measurable_id : Measurable
    (fun p : Plane => (τ,p)))).setOf

theorem ordered_meas (s t : ℝ) (n : ℕ) :
    Measurable (fun τ : Fin n → ℝ => Ordered s t τ) := by
  have h : Measurable (fun τ : Fin n → ℝ => StrictMono τ) := by
    refine Measurable.forall fun i => Measurable.forall fun j => ?_
    exact measurable_const.imp (measurableSet_lt (measurable_pi_apply i)
      (measurable_pi_apply j)).mem
  exact h.and (Measurable.forall fun i =>
    (measurableSet_lt measurable_const (measurable_pi_apply i)).mem.and
    (measurableSet_le (measurable_pi_apply i) measurable_const).mem)

@[fun_prop] theorem times_meas (n : ℕ) : Measurable (times (n := n)) :=
  .of_eval fun i => (measurable_pi_apply i).fst

theorem record_meas (T : ℝ) (hm : GateBorel A) (n m : ℕ) :
    Measurable (fun p : Tuple n × Tuple m => IsRecord T A (atoms p.2) p.1) := by
  have hs (x : Tuple n) (y : Tuple m) : IsRecord T A (atoms y) x ↔
      Ordered 0 T (times x) ∧ (∀ i, x i ∈ A (record x)) ∧
        atoms y (A (record x)) = n ∧ ∀ i, atoms y {x i} = 1 := by
    unfold IsRecord
    exact and_congr_right fun h => match_iff (times_injective h.1) _ _
  simp_rw [hs]
  refine ((ordered_meas 0 T n).comp ((times_meas n).comp measurable_fst)).and ?_
  have gate {X : Type} [MeasurableSpace X] {f : X → Tuple n} (hf : Measurable f)
      {g : X → Plane} (hg : Measurable g) : Measurable (fun x => g x ∈ A (record (f x))) :=
    (hm n).comp (((times_meas n).comp hf).prodMk hg)
  refine (Measurable.forall fun i => gate measurable_fst
    ((measurable_pi_apply i).comp measurable_fst)).and ?_
  apply Measurable.and
  · apply Measurable.eq_const
    simp_rw [atoms_apply]
    apply Finset.measurable_fun_sum
    intro j _
    simp only [Set.indicator_apply]
    exact Measurable.ite (gate measurable_fst
      ((measurable_pi_apply j).comp measurable_snd)).setOf measurable_const measurable_const
  · refine Measurable.forall fun i => Measurable.eq_const ?_ 1
    simp_rw [atoms_apply]
    apply Finset.measurable_fun_sum
    intro j _
    simp only [Set.indicator_apply, Set.mem_singleton_iff]
    exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)) measurable_const measurable_const

def score (T : ℝ) (A : Gate) (f : Tuple n → ℝ≥0∞) (z : Tuple n) (N : Measure Plane) :=
  if IsRecord T A N z then f z else 0

theorem score_meas (T : ℝ) (hm : GateBorel A) {f : Tuple n → ℝ≥0∞} (hf : Measurable f)
    (m : ℕ) : Measurable (fun p : Tuple n × Tuple m => score T A f p.1 (atoms p.2)) :=
  Measurable.ite (record_meas T hm n m).setOf (hf.comp measurable_fst) measurable_const

theorem score_off (T : ℝ) (A : Gate) (f : Tuple n → ℝ≥0∞)
    (x : Tuple n) (N : Measure Plane) (h : ¬Function.Injective x) :
    score T A f x N = 0 := ite_eq_right (fun e => h (times_injective e.1.1))

theorem unique_score {N : Measure Plane} [IsFiniteMeasure N] {z : Tuple n}
    (hc : Causal A) (h : IsRecord T A N z) (f : Tuple n → ℝ≥0∞) :
    select (score T A f) N = f z := by
  have he : (fun x => score T A f x N) = ({z} : Set (Tuple n)).indicator (fun _ => f z) := by
    ext1 x
    by_cases hx : IsRecord T A N x
    · have := unique hc h hx
      subst x
      simp [score,h]
    · have hn : x ≠ z := fun e => hx (e.symm ▸ h)
      simp [score,hx,hn]
  unfold select
  rw [he, lintegral_indicator_const (measurableSet_singleton z), Measure.pi_singleton]
  simp [h.unit]

theorem no_score {N : Measure Plane} (h : ∀ x : Tuple n, ¬IsRecord T A N x)
    (f : Tuple n → ℝ≥0∞) : select (score T A f) N = 0 := by
  simp [select, score, h]

theorem score_le {N : Measure Plane} [IsFiniteMeasure N]
    (hc : Causal A) {f : Tuple n → ℝ≥0∞} (hf : ∀ z, f z ≤ 1) :
    select (score T A f) N ≤ 1 := by
  by_cases h : ∃ z : Tuple n, IsRecord T A N z
  · obtain ⟨z,hz⟩ := h
    rw [unique_score hc hz]
    exact hf z
  · rw [no_score (not_exists.mp h)]
    exact bot_le

def eligible (T : ℝ) (A : Gate) (z : Tuple n) :=
  Ordered 0 T (times z) ∧ ∀ i, z i ∈ A (record z)

theorem insert_iff (z : Tuple n) (N : Measure Plane) :
    IsRecord T A (atoms z + N) z ↔ eligible T A z ∧ N (A (record z)) = 0 := by
  constructor
  · intro h
    have hi := h.accepted
    have he := h.2
    rw [Measure.restrict_add, restrict_atoms hi] at he
    refine ⟨⟨h.1,hi⟩, Measure.restrict_eq_zero.mp ?_⟩
    rw [← Measure.add_right_inj (atoms z), add_zero]
    exact he
  · rintro ⟨⟨ho,hi⟩,hz⟩
    exact ⟨ho, by rw [Measure.restrict_add, restrict_atoms hi,
      Measure.restrict_eq_zero.mpr hz, add_zero]⟩

theorem score_formula (T : ℝ) (hm : GateBorel A) {f : Tuple n → ℝ≥0∞} (hf : Measurable f)
    (ν : Measure Plane) [IsFiniteMeasure ν] :
    average ν (select (score T A f)) =
      ∫⁻ z, (if eligible T A z then f z else 0) *
        ex (-(ν (A (record z))).toReal) ∂iid ν n := by
  rw [extraction _ ν (score_meas T hm hf) (score_off T A f)]
  apply lintegral_congr
  intro x
  have h (M : Measure Plane) : score T A f x (atoms x + M) =
      if M (A (record x)) = 0 then (if eligible T A x then f x else 0) else 0 := by
    unfold score
    simp only [insert_iff]
    split_ifs <;> tauto
  simp_rw [h]
  exact void ν (hm.section_meas _) _

end Points

end CountingBounds.Hidden
end

/-!
# Exhausting the height coordinate of the Poisson driver

No boundedness assumption on the feedback is used. In a calculation with
two cutoffs, first let the raw window grow, keeping the selected points
in a fixed small box. Then remove that second cutoff by monotonicity.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

def box (T : ℝ) (k : ℕ) : Set Plane := Ioc 0 T ×ˢ Ioc 0 (k:ℝ)

theorem box_meas (T : ℝ) (k : ℕ) : MeasurableSet (box T k) :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem box_bound (T : ℝ) (k : ℕ) : Bornology.IsBounded (box T k) :=
  (Metric.isBounded_Ioc _ _).prod (Metric.isBounded_Ioc _ _)

theorem box_pos (T : ℝ) (k : ℕ) : box T k ⊆ quadrant := fun _ h => ⟨h.1.1,h.2.1⟩

theorem box_mono (T : ℝ) : Monotone (box T) := by
  intro i j hij p hp
  exact ⟨hp.1,hp.2.1,hp.2.2.trans (Nat.cast_le.mpr hij)⟩

instance : SigmaFinite area := by unfold area; infer_instance

instance (T : ℝ) (k : ℕ) : IsFiniteMeasure (area.restrict (box T k)) := by
  apply isFiniteMeasure_restrict.mpr
  rw [area, box, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  finiteness

def strip (T : ℝ) : Set Plane := Ioc 0 T ×ˢ Ioi 0

theorem eventually_box {T : ℝ} {p : Plane} (hp : p ∈ strip T) :
    ∀ᶠ k : ℕ in atTop, p ∈ box T k := by
  obtain ⟨m,hm⟩ := exists_nat_gt p.2
  exact (eventually_ge_atTop m).mono fun _ hk => ⟨hp.1,hp.2,hm.le.trans (Nat.cast_le.mpr hk)⟩

def silence (x : ℝ≥0∞) := if x = ∞ then 0 else ex (-x.toReal)

@[fun_prop] theorem measurable_silence : Measurable silence :=
  Measurable.ite (measurableSet_singleton ∞) measurable_const
    (measurable_ex.comp measurable_id.ennreal_toReal.neg)

theorem survival_lim {T : ℝ} {S : Set Plane} (hs : S ⊆ strip T) :
    Tendsto (fun k => ex (-((area.restrict (box T k)) S).toReal)) atTop
      (𝓝 (silence (area S))) := by
  let x := fun k => (area.restrict (box T k)) S
  have he : (⋃ k, S ∩ box T k) = S := by
    ext p
    rw [mem_iUnion]
    exact ⟨fun ⟨_,h⟩ => h.1, fun h => (eventually_box (hs h)).exists.imp fun _ hx => ⟨h,hx⟩⟩
  have hl : Tendsto x atTop (𝓝 (area S)) := by
    have h := tendsto_measure_iUnion_atTop (μ := area) (s := fun k => S ∩ box T k)
      (fun _ _ hij => inter_subset_inter_right _ (box_mono T hij))
    rw [he] at h
    simpa only [x, Function.comp_def, Measure.restrict_apply' (box_meas _ _)] using h
  have hf (k : ℕ) : x k ≠ ∞ := measure_ne_top _ _
  unfold silence
  split
  next h =>
    rw [h] at hl
    have hr : Tendsto (fun k => (x k).toReal) atTop atTop := by
      refine tendsto_atTop.mpr ?_
      intro b
      obtain ⟨n,hn⟩ := exists_nat_gt b
      filter_upwards [ENNReal.tendsto_nhds_top_iff_nat.mp hl n] with k hk
      rw [← ENNReal.ofReal_natCast] at hk
      exact hn.le.trans ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hf k)).mp hk).le
    simpa only [ENNReal.ofReal_zero, Function.comp_def, x, ex] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hr)
  next h =>
    exact (continuous_ex.tendsto _).comp ((ENNReal.tendsto_toReal h).comp hl).neg

theorem gate_measure (ν : Measure Plane) [SFinite ν] {A : Gate} (hm : GateBorel A)
    (n : ℕ) : Measurable (fun z : Tuple n => ν (A (record z))) := by
  have hg : MeasurableSet {p : Tuple n × Plane | p.2 ∈ A (record p.1)} :=
    ((hm n).comp (((times_meas n).comp measurable_fst).prodMk measurable_snd)).setOf
  have h := Measurable.lintegral_prod_right' (ν := ν)
    (measurable_const.indicator hg : Measurable
      ({p : Tuple n × Plane | p.2 ∈ A (record p.1)}.indicator (fun _ => (1:ℝ≥0∞))))
  have he (z : Tuple n) : (fun p => {a : Tuple n × Plane | a.2 ∈ A (record a.1)}.indicator
      (fun _ => (1:ℝ≥0∞)) (z,p)) = (A (record z)).indicator (fun _ => 1) := by
    ext1 p
    simp only [Set.indicator_apply,mem_ofPred_eq]
  simp_rw [he, lintegral_indicator_const (hm.section_meas _), one_mul] at h
  exact h

theorem eligible_meas (T : ℝ) {A : Gate} (hm : GateBorel A) (n : ℕ) :
    MeasurableSet {z : Tuple n | eligible T A z} := by
  apply Measurable.setOf
  exact ((ordered_meas 0 T n).comp (times_meas n)).and (Measurable.forall fun i =>
    (hm n).comp ((times_meas n).prodMk (measurable_pi_apply i)))

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} {N : Γ → Measure Plane}

theorem UnitPoisson.finite (h : UnitPoisson P N) (T : ℝ) :
    ∀ᵐ γ ∂P, ∀ k, IsFiniteMeasure ((N γ).restrict (box T k)) := by
  rw [ae_all_iff]
  intro k
  let f : Measure Plane → ℝ≥0∞ := fun M => if M univ = ∞ then 1 else 0
  have hz {m : ℕ} (z : Tuple m) : f (atoms z) = 0 := by simp [f]
  obtain ⟨hm,he⟩ := h.law _ (box_meas T k) (box_bound _ _) (box_pos _ _) f (by intro m; simp_rw [hz]; fun_prop)
  simp only [average, hz, lintegral_zero, mul_zero, tsum_zero] at he
  filter_upwards [(lintegral_eq_zero_iff hm).mp he] with γ hγ
  exact ⟨lt_top_iff_ne_top.mpr (by simpa [f] using hγ)⟩

variable {n : ℕ} {T : ℝ} {A : Gate}

theorem IsRecord.eventually {M : Measure Plane} {z : Tuple n} (h : IsRecord T A M z)
    (hm : GateBorel A) (hs : ∀ r, A r ⊆ strip T) :
    ∀ᶠ k in atTop, IsRecord T A (M.restrict (box T k)) z := by
  filter_upwards [eventually_all.mpr (fun i => eventually_box (hs _ (h.accepted i)))] with k hk
  exact ⟨h.1, by rw [Measure.restrict_comm (hm.section_meas _), h.2, restrict_atoms hk]⟩

def inside (T : ℝ) (n k : ℕ) := Set.univ.pi (fun _ : Fin n => box T k)

theorem inside_meas (T : ℝ) (n k : ℕ) : MeasurableSet (inside T n k) :=
  MeasurableSet.univ_pi fun _ => box_meas _ _

theorem inside_mono (T : ℝ) (n : ℕ) : Monotone (inside T n) :=
  fun _ _ h _ hz i hi => box_mono T h (hz i hi)

theorem eligible.eventually {z : Tuple n} (h : eligible T A z)
    (hs : ∀ r, A r ⊆ strip T) : ∀ᶠ k in atTop, z ∈ inside T n k := by
  simpa only [inside, mem_univ_pi] using
    (eventually_all.mpr (fun i => eventually_box (hs _ (h.2 i))))

theorem actual_eventually {M : Measure Plane} {m : ℕ} {z : Tuple m}
    (h : IsRecord T A M z) (hc : Causal A) (hm : GateBorel A)
    (hs : ∀ r, A r ⊆ strip T) (hf : ∀ k, IsFiniteMeasure (M.restrict (box T k)))
    (n l : ℕ) (f : Record → ℝ≥0∞) :
    ∀ᶠ k in atTop,
      select (score T A ((inside T n l).indicator (fun x => f (record x))))
        (M.restrict (box T k)) =
      if m = n then (inside T m l).indicator (fun x => f (record x)) z else 0 := by
  filter_upwards [h.eventually hm hs] with k hk
  by_cases he : m = n
  · subst m
    rw [ite_eq_left rfl, unique_score hc hk]
  · rw [ite_eq_right he]
    apply no_score
    intro y hy
    exact he (congrArg Sigma.fst (same_record hc hk hy))

end Points

end CountingBounds.Hidden
end

/-!
# Uniqueness from tests on disjoint cells

The product of diffuse measures lives on injective tuples. There each
tuple has a product neighbourhood made of disjoint open cells. Equality
on these cells and of the two total masses is enough for equality.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

variable {n : ℕ}

theorem iid_injective (ν : Measure Plane) [SigmaFinite ν] [NullSingletonClass ν] (n : ℕ) :
    ∀ᵐ z ∂iid ν n, Function.Injective z := by
  cases n with
  | zero =>
    exact ae_of_all _ fun _ _ _ _ => Subsingleton.elim _ _
  | succ n =>
    suffices h : ∀ᵐ z ∂iid ν (n+1), ∀ i j, i ≠ j → z i ≠ z j from
      h.mono fun _ hz _ _ he => by_contra fun hne => hz _ _ hne he
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    subst j
    have h : ∀ᵐ x ∂ν.prod (iid ν n), x.1 ≠ x.2 k := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst
        ((measurable_pi_apply k).comp measurable_snd)).compl).mpr
      exact ae_of_all _ fun x => (Measure.ae_eval_ne (fun _ : Fin n => ν) k x).mono fun _ h => Ne.symm h
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) i
    rw [← hp.map_eq] at h
    exact (ae_of_ae_map hp.measurable.aemeasurable h).mono fun _ h _ => h

def cell (z : Tuple n) (i : Fin n) :=
  ⋂ j : {j : Fin n // j ≠ i}, {p : Plane | dist p (z i) < dist p (z j)}

theorem cell_open (z : Tuple n) (i : Fin n) : IsOpen (cell z i) :=
  isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)

theorem cell_disjoint (z : Tuple n) : Pairwise (Function.onFun Disjoint (cell z)) := by
  intro i j h
  refine disjoint_left.mpr fun x hp hq => ?_
  have h1 : dist x (z i) < dist x (z j) := mem_iInter.mp hp ⟨j,Ne.symm h⟩
  exact h1.not_ge (le_of_lt (show dist x (z j) < dist x (z i) from mem_iInter.mp hq ⟨i,h⟩))

theorem cell_self {z : Tuple n} (h : Function.Injective z) : z ∈ univ.pi (cell z) := by
  rw [mem_univ_pi]
  exact fun i => mem_iInter.mpr fun j => by
    simpa only [mem_ofPred_eq,dist_self] using dist_pos.mpr (h.ne (Ne.symm j.prop))

theorem disjoint_cells (ν : Measure Plane) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (M : Measure (Tuple n)) (hm : M univ = (iid ν n) univ)
    (h : ∀ S : Fin n → Set Plane, (∀ i, MeasurableSet (S i)) →
      Pairwise (Function.onFun Disjoint S) → M (univ.pi S) = ∏ i, ν (S i)) :
    iid ν n = M := by
  let C := fun z : Tuple n => univ.pi (cell z)
  have hc : ∀ z, (iid ν n).restrict (C z) = M.restrict (C z) := by
    intro z
    unfold iid C
    rw [Measure.restrict_pi_pi]
    apply Measure.pi_eq
    intro s hs
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← pi_inter_distrib]
    have hd : Pairwise (Function.onFun Disjoint (fun i => s i ∩ cell z i)) :=
      fun _ _ e => (cell_disjoint z e).mono inter_subset_right inter_subset_right
    rw [h _ (fun i => (hs i).inter (cell_open z i).measurableSet) hd]
    exact Finset.prod_congr rfl fun i _ => (Measure.restrict_apply (hs i)).symm
  obtain ⟨t,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable C
    (fun z => isOpen_set_pi (Set.finite_univ) (fun _ _ => cell_open z _))
  have eq : (iid ν n).restrict (⋃ z, C z) = M.restrict (⋃ z, C z) := by
    rw [← he]
    exact (Measure.restrict_biUnion_congr ht).mpr fun z _ => hc z
  have hs : ∀ᵐ z ∂iid ν n, z ∈ ⋃ x, C x :=
    (iid_injective ν n).mono fun z hz => mem_iUnion.mpr ⟨z,cell_self hz⟩
  rw [Measure.restrict_eq_self_of_ae_mem hs] at eq
  exact Measure.eq_of_le_of_measure_univ_eq (eq.le.trans Measure.restrict_le_self) hm.symm

end Points

end CountingBounds.Hidden
end

/-!
# Limits in the Poisson likelihood

The actual record is only required to solve the thinning equation almost
surely. No density or hazard property of this record is presupposed.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} {N : Γ → Measure Plane}
  {T : ℝ} {A : Gate} {Y : Γ → Record} {f : Record → ℝ≥0∞}

def Realized (P : Measure Γ) (T : ℝ) (A : Gate) (N : Γ → Measure Plane) (Y : Γ → Record) :=
  ∀ᵐ γ ∂P, ∃ (m : ℕ) (z : Tuple m), IsRecord T A (N γ) z ∧ Y γ = record z

def clipped (T : ℝ) (f : Record → ℝ≥0∞) (n l : ℕ) : Tuple n → ℝ≥0∞ :=
  (inside T n l).indicator (fun z => f (record z))

def windowScore (T : ℝ) (A : Gate) (N : Γ → Measure Plane) (f : Record → ℝ≥0∞)
    (n l k : ℕ) (γ : Γ) :=
  select (score T A (clipped T f n l)) ((N γ).restrict (box T k))

def trunc (T : ℝ) (A : Gate) (N : Γ → Measure Plane) (f : Record → ℝ≥0∞)
    (n l : ℕ) (γ : Γ) := liminf (fun k => windowScore T A N f n l k γ) atTop

theorem clipped_meas (T : ℝ) (n l : ℕ)
    (hf : Measurable (fun τ => f ⟨n,τ⟩)) : Measurable (clipped T f n l) :=
  (hf.comp (times_meas n)).indicator (inside_meas T n l)

theorem clipped_le (T : ℝ) (n l : ℕ) (hb : ∀ r, f r ≤ 1) (z : Tuple n) :
    clipped T f n l z ≤ 1 := by
  simp only [clipped, indicator_apply]
  split <;> [apply hb; exact bot_le]

theorem window_law (hp : UnitPoisson P N) (hm : GateBorel A) (T : ℝ) (n l k : ℕ)
    (hf : Measurable (fun τ => f ⟨n,τ⟩)) :
    Measurable (windowScore T A N f n l k) ∧
    (∫⁻ γ, windowScore T A N f n l k γ ∂P) =
      ∫⁻ z, (if eligible T A z then clipped T f n l z else 0) *
         ex (-((area.restrict (box T k)) (A (record z))).toReal)
            ∂iid (area.restrict (box T k)) n := by
  have h := clipped_meas T n l hf
  obtain ⟨h1,h2⟩ := hp.law _ (box_meas T k) (box_bound _ _) (box_pos _ _)
    _ (selected_measurable _ (score_meas T hm h) (score_off _ _ _))
  exact ⟨h1,h2.trans (score_formula T hm h _)⟩

theorem window_eq (hp : UnitPoisson P N) (hm : GateBorel A) (T : ℝ) (n l k : ℕ)
    (hf : Measurable (fun τ => f ⟨n,τ⟩)) (hl : l ≤ k) :
    (∫⁻ γ, windowScore T A N f n l k γ ∂P) =
      ∫⁻ z : Tuple n in inside T n l, (if eligible T A z then f (record z) else 0) *
         ex (-((area.restrict (box T k)) (A (record z))).toReal) ∂iid area n := by
  rw [(window_law hp hm T n l k hf).2]
  have he : (iid (area.restrict (box T k)) n).restrict (inside T n l) =
      (iid area n).restrict (inside T n l) := by
    simp only [iid,inside,Measure.restrict_pi_pi,Measure.restrict_restrict_of_subset (box_mono T hl)]
  rw [← he, ← lintegral_indicator (inside_meas T n l)]
  apply lintegral_congr
  intro z
  simp only [clipped,indicator_apply]
  split_ifs <;> simp

theorem window_tendsto (hp : UnitPoisson P N) (hc : Causal A) (hm : GateBorel A)
    (hs : ∀ r, A r ⊆ strip T) (hr : Realized P T A N Y) (f : Record → ℝ≥0∞)
    (n l : ℕ) :
    ∀ᵐ γ ∂P, Tendsto (fun k => windowScore T A N f n l k γ) atTop
      (𝓝 (trunc T A N f n l γ)) := by
  filter_upwards [hr, hp.finite T] with γ hγ hf
  obtain ⟨m,z,hz,_⟩ := hγ
  have h := tendsto_const_nhds.congr' (EventuallyEq.symm (actual_eventually hz hc hm hs hf n l f))
  unfold trunc windowScore clipped
  rw [h.liminf_eq]
  exact h

instance (T : ℝ) (n l : ℕ) :
    IsFiniteMeasure ((iid area n).restrict (inside T n l)) := by
  rw [iid, inside, Measure.restrict_pi_pi]
  infer_instance

theorem first_limit [IsProbabilityMeasure P] (hp : UnitPoisson P N)
    (hc : Causal A) (hm : GateBorel A) (hs : ∀ r, A r ⊆ strip T)
    (hr : Realized P T A N Y) (n l : ℕ) (hf : Measurable (fun τ => f ⟨n,τ⟩))
    (hb : ∀ r, f r ≤ 1) :
    (∫⁻ γ, trunc T A N f n l γ ∂P) =
      ∫⁻ z : Tuple n in inside T n l,
        (if eligible T A z then f (record z) else 0) *
          silence (area (A (record z))) ∂iid area n := by
  have h1 := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ => 1)
    (fun k => (window_law hp hm T n l k hf).1)
    (fun k => (hp.finite T).mono fun γ hγ => score_le (N := (N γ).restrict (box T k))
      hc (clipped_le T n l hb)) (by simp) (window_tendsto hp hc hm hs hr f n l)
  let g : Tuple n → ℝ≥0∞ := fun z => if eligible T A z then f (record z) else 0
  have hg : Measurable g :=
    Measurable.ite (eligible_meas T hm n) (hf.comp (times_meas n)) measurable_const
  have hb' (z : Tuple n) : g z ≤ 1 := by unfold g; split <;> [apply hb; exact bot_le]
  refine tendsto_nhds_unique_of_eventuallyEq h1 (g := fun k =>
    ∫⁻ z in inside T n l, g z * ex (-((area.restrict (box T k))
      (A (record z))).toReal) ∂iid area n) ?_
        ((eventually_ge_atTop l).mono fun k hk => window_eq hp hm T n l k hf hk)
  apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
  · intro k
    exact hg.mul (measurable_ex.comp (gate_measure _ hm n).ennreal_toReal.neg)
  · intro k
    exact ae_of_all _ fun z => (mul_le_of_le_one_right' (by
      simpa using ex_mono (neg_nonpos.mpr (ENNReal.toReal_nonneg
        (a := (area.restrict (box T k)) (A (record z))))))).trans (hb' z)
  · rw [lintegral_const, one_mul]
    exact measure_ne_top _ _
  · exact ae_of_all _ fun z => ENNReal.Tendsto.const_mul (survival_lim (hs _))
      (.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hb' z)))

theorem trunc_actual (hp : UnitPoisson P N) (hc : Causal A) (hm : GateBorel A)
    (hs : ∀ r, A r ⊆ strip T) (hr : Realized P T A N Y)
    (f : Record → ℝ≥0∞) (n : ℕ) :
    ∀ᵐ γ ∂P, ∃ (m : ℕ) (z : Tuple m), eligible T A z ∧ Y γ = record z ∧
      ∀ l, trunc T A N f n l γ = if m = n then clipped T f m l z else 0 := by
  filter_upwards [hr,hp.finite T] with γ hγ hf
  obtain ⟨m,z,hz,hy⟩ := hγ
  refine ⟨m,z,⟨hz.1,hz.accepted⟩,hy,fun l => ?_⟩
  exact (tendsto_const_nhds.congr' (EventuallyEq.symm (actual_eventually hz hc hm hs hf n l f))).liminf_eq

/-- The ordered selected points, including their still unobserved heights. -/
theorem density [IsProbabilityMeasure P] (hp : UnitPoisson P N) (hc : Causal A)
    (hm : GateBorel A) (hs : ∀ r, A r ⊆ strip T)
    (hr : Realized P T A N Y) (n : ℕ) (hf : Measurable (fun τ => f ⟨n,τ⟩))
    (hb : ∀ r, f r ≤ 1) :
    (∫⁻ γ, if (Y γ).1 = n then f (Y γ) else 0 ∂P) =
      ∫⁻ z : Tuple n, (if eligible T A z then f (record z) else 0) *
        silence (area (A (record z))) ∂iid area n := by
  have h := trunc_actual hp hc hm hs hr f n
  have h1 : Tendsto (fun l => ∫⁻ γ, trunc T A N f n l γ ∂P) atTop
      (𝓝 (∫⁻ γ, if (Y γ).1 = n then f (Y γ) else 0 ∂P)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    · intro l
      exact Measurable.liminf (fun k => (window_law hp hm T n l k hf).1)
    · intro l
      filter_upwards [h] with γ hγ
      obtain ⟨m,z,_,_,he⟩ := hγ
      rw [he l]
      split <;> [apply clipped_le T m l hb; exact bot_le]
    · simp
    · filter_upwards [h] with γ hγ
      obtain ⟨m,z,hz,hy,he⟩ := hγ
      apply tendsto_const_nhds.congr'
      filter_upwards [hz.eventually hs] with l hl
      simp only [he l,hy,record,clipped,indicator_of_mem hl]
  let g := fun z : Tuple n => (if eligible T A z then f (record z) else 0) *
    silence (area (A (record z)))
  have hg : Measurable g :=
    (Measurable.ite (eligible_meas T hm n) (hf.comp (times_meas n)) measurable_const).mul
      (measurable_silence.comp (gate_measure _ hm n))
  have h2 : Tendsto (fun l => ∫⁻ z, (inside T n l).indicator g z ∂iid area n) atTop
      (𝓝 (∫⁻ z, g z ∂iid area n)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun l => (hg.indicator (inside_meas _ _ _)).aemeasurable
    · exact ae_of_all _ fun _ _ _ h => indicator_le_indicator_of_subset (inside_mono T n h) (fun _ => bot_le) _
    · apply ae_of_all
      intro z
      by_cases hz : eligible T A z
      · apply tendsto_const_nhds.congr'
        filter_upwards [hz.eventually hs] with l hl
        exact (indicator_of_mem hl _).symm
      · simp [g,hz,indicator_apply]
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 (Eventually.of_forall fun l => ?_)
  dsimp only
  rw [lintegral_indicator (inside_meas T n l)]
  exact first_limit hp hc hm hs hr n l hf hb

end Points

end CountingBounds.Hidden
end

/-!
# A raw point process by independent Poisson counts

Listing is arbitrary measurable encoding of a locally finite counting
measure. Its order, independence, uniqueness, and distribution are not
prescribed. All stochastic information is in the law on disjoint sets.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} {N : Γ → Measure Plane}
  {ν : Measure Plane}

/-- A measurable finite list, in any order, possibly with multiplicity. -/
structure Listing (M : Γ → Measure Plane) where
  size : Γ → ℕ
  coord : ∀ n, Γ → Tuple n
  size_meas : Measurable size
  coord_meas : ∀ n, Measurable (coord n)
  points : ∀ γ, M γ = atoms (coord (size γ) γ)

/-- Mass function of the Poisson distribution. -/
def poisson (b : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ := ex (-b.toReal) / k.factorial * b ^ k

def IndependentCounts (P : Measure Γ) (N : Γ → Measure Plane) (ν : Measure Plane) :=
  ∀ (ι : Type) [Fintype ι] (S : ι → Set Plane), (∀ i, MeasurableSet (S i)) →
    Pairwise (Function.onFun Disjoint S) → ∀ k : ι → ℕ,
      P {γ | ∀ i, N γ (S i) = k i} = ∏ i, poisson (ν (S i)) (k i)

/-- Unit intensity on the plane, specified solely by independent counts.
The part outside positive time and positive heights is never used. -/
structure Scattered (P : Measure Γ) (N : Γ → Measure Plane) : Prop where
  localList : ∀ D : Set Plane, MeasurableSet D → Bornology.IsBounded D → D ⊆ quadrant →
    Nonempty (Listing (fun γ => (N γ).restrict D))
  counts : ∀ (ι : Type) [Fintype ι] (S : ι → Set Plane),
    (∀ i, MeasurableSet (S i)) → (∀ i, Bornology.IsBounded (S i)) → (∀ i, S i ⊆ quadrant) →
    Pairwise (Function.onFun Disjoint S) → ∀ k : ι → ℕ,
      P {γ | ∀ i, N γ (S i) = k i} = ∏ i, poisson (area (S i)) (k i)

theorem Scattered.window (h : Scattered P N) {D : Set Plane}
    (hm : MeasurableSet D) (hb : Bornology.IsBounded D) (hq : D ⊆ quadrant) :
    IndependentCounts P (fun γ => (N γ).restrict D) (area.restrict D) := by
  intro ι _ S hs hd k
  have he (i) (M : Measure Plane) : M.restrict D (S i) = M (S i ∩ D) :=
    Measure.restrict_apply (hs i)
  simp_rw [he]
  exact h.counts ι (fun i => S i ∩ D) (fun i => (hs i).inter hm)
    (fun _ => hb.subset inter_subset_right) (fun _ => inter_subset_right.trans hq)
    (fun _ _ e => (hd e).mono inter_subset_left inter_subset_left) k

theorem IndependentCounts.number (h : IndependentCounts P N ν) (n : ℕ) :
    P {γ | N γ univ = n} = poisson (ν univ) n := by
  simpa using h Unit (fun _ => univ) (fun _ => MeasurableSet.univ)
    (fun _ _ he => (he (Subsingleton.elim _ _)).elim) (fun _ => n)

/-- Exactly one in each of n disjoint cells and zero outside. -/
theorem IndependentCounts.ones [IsFiniteMeasure ν] (h : IndependentCounts P N ν)
    {n : ℕ} {S : Fin n → Set Plane} (hs : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Function.onFun Disjoint S)) :
    P {γ | N γ univ = n ∧ ∀ i, N γ (S i) = 1} =
      ex (-(ν univ).toReal) * ∏ i, ν (S i) := by
  let A : Option (Fin n) → Set Plane := fun x => x.elim (⋃ i, S i)ᶜ S
  have hm (i) : MeasurableSet (A i) := by
    cases i
    · exact (MeasurableSet.iUnion hs).compl
    · exact hs _
  have ha : Pairwise (Function.onFun Disjoint A) := by
    intro i j e
    cases i <;> cases j
    · exact (e rfl).elim
    · exact disjoint_compl_left.mono_right (subset_iUnion S _)
    · exact disjoint_compl_right.mono_left (subset_iUnion S _)
    · exact hd (fun h => e (congrArg some h))
  have hu : ⋃ i, A i = univ := by
    rw [iUnion_option]
    exact compl_union_self _
  let k : Option (Fin n) → ℕ := fun i => i.elim 0 (fun _ => 1)
  have he : {γ | N γ univ = n ∧ ∀ i, N γ (S i) = 1} =
      {γ | ∀ i, N γ (A i) = k i} := by
    ext γ
    have hu' : N γ univ = N γ (A none) + ∑ i, N γ (S i) := by
      rw [← hu,measure_iUnion ha hm,tsum_fintype,Fintype.sum_option]
      rfl
    have he' (hf : ∀ i, N γ (S i) = 1) : N γ univ = N γ (A none) + n := by
      rw [hu']
      simp [hf]
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hn,hf⟩ i
      cases i
      · rw [he' hf] at hn
        have h0 : N γ (A none) = 0 := (ENNReal.add_left_inj (ENNReal.natCast_ne_top n)).mp
          (by rwa [zero_add])
        simpa [k] using h0
      · simpa [A,k] using hf _
    · intro hi
      have hf (i) : N γ (S i) = 1 := by simpa [A,k] using hi (some i)
      exact ⟨by rw [he' hf, hi none]; simp [k],hf⟩
  have hx : (ν univ).toReal = ∑ i, (ν (A i)).toReal := by
    rw [← hu,measure_iUnion ha hm,tsum_fintype,ENNReal.toReal_sum (by intros; finiteness)]
  rw [he,h _ A hm ha k,hx, ← Finset.sum_neg_distrib,ex,Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (by intros; positivity), Fintype.prod_option,
    Fintype.prod_option]
  simp [A,k,poisson,ex,Finset.prod_mul_distrib,mul_assoc]

end Points

end CountingBounds.Hidden
end
