module

public import CountingBounds.Model.Poisson
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Measurable space and unnormalised ordered-time reference

This measure has mass T^n/n! on each length n, with no extra factorial
on the ordered simplex.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Set
open Points

abbrev stamp (n : ℕ) : (Fin n → ℝ) → Record := fun τ => ⟨n,τ⟩

theorem stamp_pre {S : Set Record} : MeasurableSet S ↔
    ∀ n, MeasurableSet (stamp n ⁻¹' S) := by
  exact MeasurableSpace.measurableSet_iInf (s := S)
    (m := fun n => MeasurableSpace.map (stamp n) inferInstance)

@[fun_prop] theorem stamp_meas (n : ℕ) : Measurable (stamp n) :=
  fun _ h => stamp_pre.mp h n

theorem stamp_emb (n : ℕ) : MeasurableEmbedding (stamp n) := by
  refine ⟨fun _ _ h => by simpa [stamp] using h, stamp_meas _, ?_⟩
  intro s hs
  apply stamp_pre.mpr
  intro m
  by_cases h : n = m
  · subst m
    have hi : Function.Injective (stamp n) := fun _ _ e => by simpa [stamp] using e
    rwa [Set.preimage_image_eq _ hi]
  · have he : stamp m ⁻¹' (stamp n '' s) = ∅ := by
      ext x
      exact iff_of_false (fun ⟨_,_,e⟩ => h (congrArg Sigma.fst e)) (notMem_empty _)
    rw [he]
    exact MeasurableSet.empty

variable {X D : Type*} [MeasurableSpace X] [MeasurableSpace D]

theorem by_length {f : Record → D} (h : ∀ n, Measurable (fun τ => f (stamp n τ))) :
    Measurable f := fun _ hs => stamp_pre.mpr fun n => h n hs

@[fun_prop] theorem length_meas : Measurable (fun r : Record => r.1) :=
  by_length fun _ => measurable_const

theorem by_length_right {f : X × Record → D}
    (h : ∀ n, Measurable (fun a : X × (Fin n → ℝ) => f (a.1,stamp n a.2))) :
    Measurable f := by
  intro s hs
  let e (n : ℕ) := Prod.map (id : X → X) (stamp n)
  have he : f ⁻¹' s = ⋃ n, e n '' (e n ⁻¹' (f ⁻¹' s)) := by
    apply Set.Subset.antisymm
    · rintro ⟨x,n,τ⟩ hx
      exact mem_iUnion.mpr ⟨n,(x,τ),hx,rfl⟩
    · exact iUnion_subset fun _ => image_preimage_subset _ _
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  exact (MeasurableEmbedding.id.prodMap (stamp_emb n)).measurableSet_image' (h n hs)

def reference (T : ℝ) : Measure Record :=
  Measure.sum fun n => ((volume : Measure (Fin n → ℝ)).restrict
    {τ | Ordered 0 T τ}).map (stamp n)

instance (T : ℝ) : SFinite (reference T) := by unfold reference; infer_instance

theorem reference_integral (T : ℝ) (f : Record → ℝ≥0∞) :
    (∫⁻ r, f r ∂reference T) =
      ∑' n, ∫⁻ τ in {τ : Fin n → ℝ | Ordered 0 T τ}, f (stamp n τ) := by
  rw [reference,lintegral_sum_measure]
  exact tsum_congr fun n => (stamp_emb n).lintegral_map _

def Good (T : ℝ) (r : Record) := Ordered 0 T r.2

theorem reference_good (T : ℝ) : ∀ᵐ r ∂reference T, Good T r := by
  rw [reference, Measure.ae_sum_iff]
  intro n
  apply ((stamp_emb n).ae_map_iff).mpr
  exact ae_restrict_mem (ordered_meas 0 T n).setOf

theorem sum_lengths {P : Measure X} {Y : X → Record} (hy : Measurable Y)
    {f : Record → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (Y x) ∂P) =
      ∑' n : ℕ, ∫⁻ x, if (Y x).1 = n then f (Y x) else 0 ∂P := by
  rw [← lintegral_tsum]
  · apply lintegral_congr
    intro x
    simp
  · exact fun n => (Measurable.ite ((length_meas.comp hy).eq_const n).setOf
      (hf.comp hy) measurable_const).aemeasurable

end CountingBounds.Hidden
end

/-!
# Measurable ordering of the atoms, including ties
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

theorem sorted {μ : Measure Plane} (h : Listed μ) :
    ∃ (n : ℕ) (z : Tuple n), μ = atoms z ∧ Monotone (embeddingReal Plane ∘ z) := by
  obtain ⟨n,z,hz⟩ := h
  refine ⟨n,z ∘ _root_.Tuple.sort (embeddingReal Plane ∘ z),?_,
    _root_.Tuple.monotone_sort (embeddingReal Plane ∘ z)⟩
  rw [atoms_perm,hz]

theorem enumerate {Γ : Type*} [MeasurableSpace Γ] {N : Γ → Measure Plane}
    (hm : ∀ s, MeasurableSet s → Measurable (fun γ => N γ s)) (h : ∀ γ, Listed (N γ)) :
    Nonempty (Listing N) := by
  choose n z hz hs using fun γ => sorted (h γ)
  have he (γ : Γ) : N γ univ = n γ := by rw [hz,atoms_mass]
  have hn : Measurable n := by
    apply measurable_to_countable
    intro γ
    convert (hm _ MeasurableSet.univ) (measurableSet_singleton (n γ : ℝ≥0∞)) using 1
    ext y
    simp [he]
  let f (m : ℕ) (γ : Γ) : Tuple m := if h : n γ = m then h ▸ z γ else 0
  have hz' (γ) : f (n γ) γ = z γ := by simp [f]
  refine ⟨n,f,hn,?_,fun γ => by rw [hz',hz]⟩
  intro m
  apply Measurable.of_eval
  intro i
  apply (measurableEmbedding_embeddingReal Plane).measurable_comp_iff.mp
  apply measurable_of_Iic
  intro r
  have hm' := (hn.eq_const m).setOf.ite
    (measurableSet_lt (measurable_const (a := (i.val:ℝ≥0∞))) (hm _ (ray_meas r)))
    ((measurable_const (a := embeddingReal Plane 0) (β := Γ)) (measurableSet_Iic (a := r)))
  apply hm'.congr
  ext γ
  by_cases he : n γ = m
  · subst m
    simp [Set.ite,hz']
    rw [hz]
    exact (rank_test (hs γ) i r).symm
  · simp [Set.ite, f,he]

end Points

end CountingBounds.Hidden
end

/-!
# Symmetrising an arbitrary labelling

On n disjoint cells there is exactly one valid permutation if each
cell contains one point, and no valid permutation otherwise.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

variable {n : ℕ} {S : Fin n → Set Plane}

def validOrdering (S : Fin n → Set Plane) (z : Tuple n) (e : Equiv.Perm (Fin n)) :=
  ∀ i, z (e i) ∈ S i

theorem any_hit {z : Tuple n} {s : Set Plane} (h : atoms z s = 1) : ∃ i, z i ∈ s := by
  by_contra! he
  simp [atoms_apply,he] at h

theorem exists_ordering (z : Tuple n) (hd : Pairwise (Function.onFun Disjoint S))
    (h : ∀ i, atoms z (S i) = 1) : ∃ e, validOrdering S z e := by
  choose f hf using fun i => any_hit (h i)
  have hi : Function.Injective f := by
    intro i j e
    by_contra hn
    exact disjoint_left.mp (hd hn) (e ▸ hf i) (hf j)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),hf⟩

theorem validOrdering.hit {z : Tuple n} {e : Equiv.Perm (Fin n)}
    (h : validOrdering S z e) (hd : Pairwise (Function.onFun Disjoint S))
    (i : Fin n) : atoms z (S i) = 1 := by
  rw [← atoms_perm z e,atoms_apply,Finset.sum_eq_single i]
  · exact indicator_of_mem (h i) _
  · intro j _ hj
    exact indicator_of_notMem (fun hj' => disjoint_left.mp (hd hj) (h j) hj') _
  · simp

theorem validOrdering.unique {z : Tuple n} {e e' : Equiv.Perm (Fin n)}
    (h : validOrdering S z e) (h' : validOrdering S z e')
    (hd : Pairwise (Function.onFun Disjoint S)) : e = e' := by
  ext1 i
  obtain ⟨j,hj⟩ := e'.surjective (e i)
  have he : i = j := by
    by_contra hn
    exact disjoint_left.mp (hd hn) (h i) (by rw [← hj]; exact h' j)
  rw [he] at hj ⊢
  exact hj.symm

theorem perm_indicator (z : Tuple n) (hd : Pairwise (Function.onFun Disjoint S)) :
    (∑ e : Equiv.Perm (Fin n), (univ.pi S).indicator (fun _ => (1:ℝ≥0∞)) (z ∘ e)) =
      if ∀ i, atoms z (S i) = 1 then 1 else 0 := by
  by_cases h : ∀ i, atoms z (S i) = 1
  · obtain ⟨e,he⟩ := exists_ordering z hd h
    rw [ite_eq_left h,Finset.sum_eq_single e]
    · exact indicator_of_mem (mem_univ_pi.mpr he) _
    · intro i _ hi
      exact indicator_of_notMem
        (fun h' => hi (validOrdering.unique (mem_univ_pi.mp h') he hd)) _
    · simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (fun h' => h (validOrdering.hit (mem_univ_pi.mp h') hd)) _

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} {N : Γ → Measure Plane}
  {ν : Measure Plane}

namespace Listing
variable (E : Listing N)

theorem count (γ : Γ) : N γ univ = E.size γ := by rw [E.points,atoms_mass]

theorem realize (γ : Γ) (h : E.size γ = n) : N γ = atoms (E.coord n γ) := by
  rw [E.points γ,h]

include E in
theorem eval_meas {F : Measure Plane → ℝ≥0∞}
    (hf : ∀ m, Measurable (fun z : Tuple m => F (atoms z))) :
    Measurable fun γ => F (N γ) := by
  have he (γ) : F (N γ) =
      ⨆ m, if E.size γ = m then F (atoms (E.coord m γ)) else 0 := by
    rw [E.points γ]
    apply le_antisymm
    · exact le_iSup_of_le (E.size γ) (by simp)
    · refine iSup_le fun m => ?_
      split
      next hm => subst m; exact le_rfl
      · exact bot_le
  simp_rw [he]
  apply Measurable.iSup
  exact fun n => Measurable.ite (E.size_meas.eq_const n).setOf
    ((hf n).comp (E.coord_meas n)) measurable_const

def symm (P : Measure Γ) (n : ℕ) : Measure (Tuple n) :=
  ∑ e : Equiv.Perm (Fin n), (P.restrict {γ | E.size γ = n}).map (fun γ => E.coord n γ ∘ e)

theorem perm_meas (e : Equiv.Perm (Fin n)) : Measurable (fun γ => E.coord n γ ∘ e) :=
  .of_eval fun j => (measurable_pi_apply (e j)).comp (E.coord_meas n)

theorem symm_integral (P : Measure Γ) {F : Tuple n → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F z ∂E.symm P n) =
      ∫⁻ γ in {γ | E.size γ = n}, ∑ e : Equiv.Perm (Fin n), F (E.coord n γ ∘ e) ∂P := by
  unfold symm
  rw [lintegral_finsetSum_measure, lintegral_finsetSum]
  · exact Finset.sum_congr rfl fun e _ => lintegral_map hf (E.perm_meas e)
  · exact fun i _ => hf.comp (E.perm_meas i)

theorem symm_rect [IsFiniteMeasure ν] (h : IndependentCounts P N ν)
    (hs : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Function.onFun Disjoint S)) :
    E.symm P n (univ.pi S) = ex (-(ν univ).toReal) * ∏ i, ν (S i) := by
  have hi (i : Fin n) : Measurable (fun γ => N γ (S i)) := by
    refine E.eval_meas (F := fun M => M (S i)) ?_
    intro k
    simp_rw [atoms_apply]
    exact Finset.measurable_fun_sum _ fun j _ =>
      (measurable_const.indicator (hs i)).comp (measurable_pi_apply j)
  have he := E.symm_integral P (F := (univ.pi S).indicator (fun _ => 1))
    (measurable_const.indicator (MeasurableSet.univ_pi hs))
  rw [lintegral_indicator_const (MeasurableSet.univ_pi hs),one_mul] at he
  rw [he,← h.ones hs hd]
  let A := {γ | ∀ i, N γ (S i) = 1}
  have hm : MeasurableSet A := (Measurable.forall fun i => (hi i).eq_const 1).setOf
  have hm' := (E.size_meas.eq_const n).setOf
  refine Eq.trans (b := ∫⁻ γ in {γ | E.size γ = n}, A.indicator (fun _ => 1) γ ∂P) ?_ ?_
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hm'] with γ hγ
    rw [perm_indicator (E.coord n γ) hd, ← E.realize γ hγ]
    simp only [A,indicator_apply,mem_ofPred_eq]
  · rw [lintegral_indicator_const hm,one_mul,Measure.restrict_apply hm, inter_comm]
    simp only [A,E.count,Nat.cast_inj,Set.inter_def,mem_ofPred_eq]

theorem symm_univ (h : IndependentCounts P N ν) (n : ℕ) :
    E.symm P n univ = ex (-(ν univ).toReal) * (ν univ)^n := by
  have hn := h.number n
  simp only [E.count,Nat.cast_inj] at hn
  unfold symm
  rw [_root_.sum_apply]
  have ha (e : Equiv.Perm (Fin n)) :
      (P.restrict {γ | E.size γ = n}).map (fun γ => E.coord n γ ∘ e) univ =
        P {γ | E.size γ = n} := by
    rw [Measure.map_apply (E.perm_meas e) MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ]
  simp_rw [ha]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul, hn,poisson, ← mul_assoc,
    ENNReal.mul_div_cancel (by positivity) (by finiteness)]
end Listing

end Points

end CountingBounds.Hidden
end

/-!
# Integrating out Poisson heights

The remaining observations are exactly the ordered times. The reference
law and its jump and no-jump factors are derived from the raw Poisson law.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

abbrev Rate := Record → ℝ → ℝ

def gate (T : ℝ) (L : Rate) (r : Record) : Set Plane :=
  {p | p.1 ∈ Ioc 0 T ∧ p.2 ∈ Ioc 0 (L r p.1)}

def total (T : ℝ) (L : Rate) (r : Record) :=
  ∫⁻ u in Ioc 0 T, ENNReal.ofReal (L r u)

def weight (T : ℝ) (L : Rate) (r : Record) :=
  silence (total T L r) * ∏ i, ENNReal.ofReal (L r (r.2 i))

variable {T : ℝ} {L : Rate} {f : Record → ℝ≥0∞}

theorem gate_strip (T : ℝ) (L : Rate) (r : Record) : gate T L r ⊆ strip T :=
  fun _ h => ⟨h.1,h.2.1⟩

theorem gate_borel (T : ℝ) (hL : Measurable (Function.uncurry L)) :
    GateBorel (gate T L) := by
  intro n
  have h : Measurable (fun p : (Fin n → ℝ) × Plane => L (stamp n p.1) p.2.1) :=
    hL.comp (((stamp_meas n).comp measurable_fst).prodMk measurable_snd.fst)
  exact (measurableSet_Ioc.preimage measurable_snd.fst).mem.and
    ((measurableSet_lt measurable_const measurable_snd.snd).mem.and
      (measurableSet_le measurable_snd.snd h).mem)

theorem gate_area (T : ℝ) (hL : Measurable (Function.uncurry L)) (r : Record) :
    area (gate T L r) = total T L r := by
  rw [area,Measure.prod_apply ((gate_borel T hL).section_meas _),total,
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioc 0 T
  · have h : Prod.mk t ⁻¹' gate T L r = Ioc 0 (L r t) := by
      ext x
      simp only [gate,mem_preimage,mem_ofPred_eq,ht,true_and]
    rw [h,Real.volume_Ioc, sub_zero,indicator_of_mem ht]
  · have h : Prod.mk t ⁻¹' gate T L r = ∅ := by
      ext x
      simp only [gate,mem_preimage,mem_ofPred_eq,ht,false_and,notMem_empty]
    rw [h,measure_empty,indicator_of_notMem ht]

theorem integrate_heights (T : ℝ) (hL : Measurable (Function.uncurry L))
    (hf : Measurable f) (n : ℕ) :
    (∫⁻ z : Tuple n, (if eligible T (gate T L) z then f (record z) else 0) *
        silence (area (gate T L (record z))) ∂iid area n) =
    ∫⁻ τ in {τ : Fin n → ℝ | Ordered 0 T τ}, f (stamp n τ) * weight T L (stamp n τ) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => volume) (fun _ => volume)).symm
  let g := fun z : Tuple n => (if eligible T (gate T L) z then f (record z) else 0) *
        silence (area (gate T L (record z)))
  have hm := gate_borel T hL
  have hg : Measurable g :=
    (Measurable.ite (eligible_meas T hm n) (hf.comp ((stamp_meas n).comp (times_meas n)))
      measurable_const).mul (measurable_silence.comp (gate_measure _ hm n))
  refine (hp.lintegral_comp_emb e.symm.measurableEmbedding g).symm.trans ?_
  rw [lintegral_prod (fun a => g (e.symm a)) (hg.comp e.symm.measurable).aemeasurable,
    ← volume_pi (ι := Fin n) (α := fun _ => ℝ), ← lintegral_indicator (ordered_meas 0 T n).setOf]
  apply lintegral_congr
  intro τ
  by_cases ho : Ordered 0 T τ
  · let S := fun i => Ioc 0 (L (stamp n τ) (τ i))
    have he : (fun y => g (e.symm (τ,y))) = (univ.pi S).indicator
        (fun _ => f (stamp n τ) * silence (total T L (stamp n τ))) := by
      ext1 y
      have hz : eligible T (gate T L) (e.symm (τ,y)) ↔ y ∈ univ.pi S := by
        rw [mem_univ_pi]
        exact ⟨fun h i => (h.2 i).2,fun h => ⟨ho,fun i => ⟨ho.2 i,h i⟩⟩⟩
      have hr : record (e.symm (τ,y)) = stamp n τ := rfl
      simp only [g,hz,hr,gate_area T hL,indicator_apply]
      split <;> simp
    rw [indicator_of_mem (show τ ∈ {τ : Fin n → ℝ | Ordered 0 T τ} from ho)]
    change (∫⁻ y, g (e.symm (τ,y))) = _
    rw [he, lintegral_indicator_const (MeasurableSet.univ_pi fun _ => measurableSet_Ioc),
      volume_pi,Measure.pi_pi]
    simp only [Real.volume_Ioc,sub_zero,weight,stamp,mul_assoc]
  · rw [indicator_of_notMem (show τ ∉ {τ : Fin n → ℝ | Ordered 0 T τ} from ho)]
    have he (y) : ¬eligible T (gate T L) (e.symm (τ,y)) := fun h => ho h.1
    change (∫⁻ y, g (e.symm (τ,y))) = 0
    simp [g,he]

theorem record_law {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} [IsProbabilityMeasure P]
    {N : Γ → Measure Plane} {Y : Γ → Record} (hp : UnitPoisson P N)
    (hL : Measurable (Function.uncurry L)) (hc : Causal (gate T L)) (hy : Measurable Y)
    (hr : Realized P T (gate T L) N Y) (hf : Measurable f) (hb : ∀ r, f r ≤ 1) :
    (∫⁻ γ, f (Y γ) ∂P) =
      ∫⁻ r, f r * weight T L r ∂reference T := by
  rw [sum_lengths hy hf, reference_integral]
  apply tsum_congr
  intro n
  exact (density hp hc (gate_borel _ hL) (gate_strip _ _) hr n
    (hf.comp (stamp_meas n)) hb).trans (integrate_heights T hL hf n)

end Points

end CountingBounds.Hidden
end

/-!
# Deriving the finite-window point law

Symmetrisation gives the full product measure after removing the void
factor. Dividing by the number of permutations gives the unlabeled
window law, including mass-zero windows and n = 0.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ}
  {N : Γ → Measure Plane} {ν : Measure Plane}

namespace Listing
variable (E : Listing N)

theorem symm_eq [IsFiniteMeasure ν] [NullSingletonClass ν]
    (h : IndependentCounts P N ν) (n : ℕ) :
    E.symm P n = ex (-(ν univ).toReal) • iid ν n := by
  let c := ex (-(ν univ).toReal)
  have hc : c ≠ 0 := (ex_pos _).ne'
  have hf : c ≠ ∞ := (ex_lt _).ne
  have h1 : iid ν n = c⁻¹ • E.symm P n := by
    apply disjoint_cells
    · rw [smul_apply,smul_eq_mul,E.symm_univ h, ← mul_assoc,
        ENNReal.inv_mul_cancel hc hf,one_mul,Measure.pi_univ]
      simp
    · intro S hs hd
      rw [smul_apply,smul_eq_mul,E.symm_rect h hs hd, ← mul_assoc,
        ENNReal.inv_mul_cancel hc hf,one_mul]
  rw [h1,smul_smul, ENNReal.mul_inv_cancel hc hf,one_smul]

theorem atoms_integral [IsFiniteMeasure ν] [NullSingletonClass ν]
    (h : IndependentCounts P N ν) (n : ℕ) {F : Measure Plane → ℝ≥0∞}
    (hf : Measurable (fun z : Tuple n => F (atoms z))) :
    (∫⁻ γ in {γ | E.size γ = n}, F (N γ) ∂P) =
      coeff ν n * ∫⁻ z, F (atoms z) ∂iid ν n := by
  have he := E.symm_integral P hf
  rw [E.symm_eq h, lintegral_smul_measure,smul_eq_mul] at he
  have he' : ex (-(ν univ).toReal) * (∫⁻ z : Tuple n, F (atoms z) ∂iid ν n) =
      n.factorial * (∫⁻ γ in {γ | E.size γ = n}, F (N γ) ∂P) := by
    refine he.trans ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n.factorial)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (E.size_meas.eq_const n).setOf] with γ hγ
    simp only [atoms_perm, ← E.realize γ hγ, Finset.sum_const,
      Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have hp : (n.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have hq := ENNReal.natCast_ne_top n.factorial
  have eq := congrArg (fun x : ℝ≥0∞ => (n.factorial:ℝ≥0∞)⁻¹ * x) he'.symm
  rw [← mul_assoc,ENNReal.inv_mul_cancel hp hq,one_mul,← mul_assoc,
    mul_comm (↑n.factorial:ℝ≥0∞)⁻¹,← div_eq_mul_inv] at eq
  rw [coeff,ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
  exact eq

include E in
theorem average_eq [IsFiniteMeasure ν] [NullSingletonClass ν]
    (h : IndependentCounts P N ν) {F : Measure Plane → ℝ≥0∞}
    (hf : ∀ n, Measurable (fun z : Tuple n => F (atoms z))) :
    (∫⁻ γ, F (N γ) ∂P) = average ν F := by
  have he : (⋃ n, {γ | E.size γ = n}) = univ := by ext γ; simp
  have hd : Pairwise (Function.onFun Disjoint (fun n => {γ | E.size γ = n})) := by
    intro m n hmn
    exact disjoint_left.mpr fun _ h1 h2 => hmn (Eq.trans (Eq.symm h1) h2)
  have hi := lintegral_iUnion (fun n => (E.size_meas.eq_const n).setOf) hd
    (fun γ => F (N γ)) (μ := P)
  rw [he,Measure.restrict_univ] at hi
  exact hi.trans (tsum_congr fun n => E.atoms_integral h n (hf n))

end Listing

/-- From independent counts to the unlabelled finite-window law.
No iid labelling or finite-window distribution is postulated. -/
theorem Scattered.unit (h : Scattered P N) : UnitPoisson P N := by
  constructor
  intro D hm hb hq F hf
  obtain ⟨E⟩ := h.localList D hm hb hq
  let _ : IsFiniteMeasure (area.restrict D) :=
    isFiniteMeasure_restrict.mpr (hb.measure_lt_top (μ := volume.prod volume)).ne
  let _ : NullSingletonClass area := by unfold area; infer_instance
  exact ⟨E.eval_meas hf,E.average_eq (h.window hm hb hq) hf⟩

end Points

end CountingBounds.Hidden
end

/-!
# Feedback quadratic intensities

All maps of the actual and proposed records are Borel. The fact that
a realised command has finite energy is a consequence, not a premise.
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

open Set Points

/-- An independent random seed may be read by the controller and is
part of the information in the posterior. -/
structure Policy (S : Type*) [MeasurableSpace S] where
  cmd : S × Record → ℝ → Plane
  borel : Measurable (Function.uncurry cmd)
  past : ∀ s r r' t, Past r r' t → cmd (s,r) t = cmd (s,r') t

variable {Ω S Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Γ]
  {μ : Measure Ω} (B : Brownian μ) (a : Policy S)

theorem Policy.section (d : S × Record) : Measurable (a.cmd d) :=
  a.borel.comp measurable_prodMk_left

namespace Brownian

def intensity (ω : Ω) (s : S) : Rate := fun r t => q (B.Z t ω - a.cmd (s,r) t)

def like (T : ℝ) (p : (S × Record) × Ω) :=
  weight T (B.intensity a p.2 p.1.1) p.1.2

theorem intensity_meas (ω : Ω) (s : S) :
    Measurable (Function.uncurry (B.intensity a ω s)) :=
  measurable_q.comp (((B.paths ω).measurable.comp measurable_snd).sub
    (a.borel.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))

theorem gate_causal (T : ℝ) (ω : Ω) (s : S) :
    Causal (gate T (B.intensity a ω s)) := by
  intro r r' p h
  simp only [gate,mem_ofPred_eq,intensity,a.past s r r' p.1 h]

theorem joint_eval : Measurable (Function.uncurry B.Z) :=
  measurable_uncurry_of_continuous_of_measurable B.paths B.eval

set_option maxHeartbeats 600000 in
theorem like_meas (T : ℝ) : Measurable (B.like a T) := by
  have hm : Measurable (fun u : ((S × Record) × Ω) × ℝ =>
      ENNReal.ofReal (q (B.Z u.2 u.1.2 - a.cmd u.1.1 u.2))) :=
    (measurable_q.comp ((B.joint_eval.comp (measurable_snd.prodMk measurable_fst.snd)).sub
      (a.borel.comp (measurable_fst.fst.prodMk measurable_snd)))).ennreal_ofReal
  refine (measurable_silence.comp (hm.lintegral_prod_right'
    (ν := volume.restrict (Ioc 0 T)))).mul ?_
  have h : Measurable (fun v : (S × Ω) × Record =>
      ∏ i, ENNReal.ofReal (B.intensity a v.1.2 v.1.1 v.2 (v.2.2 i))) := by
    apply by_length_right
    intro n
    refine Finset.measurable_fun_prod (f := fun (i : Fin n) (y : (S × Ω) × (Fin n → ℝ)) =>
      ENNReal.ofReal (B.intensity a y.1.2 y.1.1 (stamp n y.2) (y.2 i))) Finset.univ ?_
    intro i _
    have mm : Measurable (fun y : (S × Ω) × (Fin n → ℝ) =>
        (((y.1.1,stamp n y.2),y.1.2),y.2 i)) :=
      ((measurable_fst.fst.prodMk ((stamp_meas n).comp measurable_snd)).prodMk
        measurable_fst.snd).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact hm.comp mm
  exact h.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

theorem like_eq {T : ℝ} (ht : 0 ≤ T) (d : S × Record) (he : Energy (a.cmd d) 0 T) :
    (fun ω => B.like a T (d,ω)) = B.likelihood (a.cmd d) 0 T d.2.2 := by
  ext1 ω
  have hi := B.cost_integrable (a.section d) (s := 0) ht (by rwa [zero_add]) ω
  rw [zero_add, intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hi
  have hq : total T (B.intensity a ω d.1) d.2 =
      ENNReal.ofReal (∫ t in (0:ℝ)..T, q (B.Z t ω - a.cmd d t)) := by
    rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => q_nonneg _)]
    rfl
  have hn : 0 ≤ ∫ t in (0:ℝ)..T, q (B.Z t ω - a.cmd d t) := by
    rw [intervalIntegral.integral_of_le ht]
    exact integral_nonneg fun _ => q_nonneg _
  simp only [like,weight,hq,silence,ENNReal.ofReal_ne_top, ↓reduceIte,
    ENNReal.toReal_ofReal hn]
  rfl

end Brownian

end CountingBounds.Hidden
end

/-!
# Independent Poisson counts imply local integral masses
-/

noncomputable section
namespace CountingBounds.Hidden
open MeasureTheory Filter Real
open scoped ENNReal Topology

namespace Points
open Set
open scoped Classical

variable {Γ : Type*} [MeasurableSpace Γ] {P : Measure Γ} {N : Γ → Measure Plane}

/-- The only point-process law used by the model. No atom,
marking, simplicity, listing or enumeration axiom. -/
structure Raw (P : Measure Γ) (N : Γ → Measure Plane) : Prop where
  read : Measurable N
  counts : ∀ (ι : Type) [Fintype ι] (S : ι → Set Plane),
    (∀ i, MeasurableSet (S i)) → (∀ i, Bornology.IsBounded (S i)) → (∀ i, S i ⊆ quadrant) →
    Pairwise (Function.onFun Disjoint S) → ∀ k : ι → ℕ,
      P {γ | ∀ i, N γ (S i) = k i} = ∏ i, poisson (area (S i)) (k i)

theorem poisson_total {b : ℝ≥0∞} (hb : b ≠ ∞) : ∑' k : ℕ, poisson b k = 1 := by
  have hex := NormedSpace.expSeries_div_hasSum_exp b.toReal
  rw [← Real.exp_eq_exp_ℝ] at hex
  have he := ex_add (-b.toReal) b.toReal
  rw [neg_add_cancel,ex_zero] at he
  conv_rhs => rw [he]
  unfold ex
  rw [← hex.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hex.summable,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  unfold poisson ex
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hb, ENNReal.ofReal_natCast, div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

def integer (b : ℝ≥0∞) := ∃ k : ℕ, b = k

theorem integer_meas {f : Γ → ℝ≥0∞} (hf : Measurable f) :
    MeasurableSet {γ | integer (f γ)} :=
  measurableSet_setOfPred.mpr (Measurable.exists fun k : ℕ => hf.eq_const (k:ℝ≥0∞))

namespace Raw
variable (h : Raw P N)

include h in
theorem integer_ae [IsProbabilityMeasure P] {D : Set Plane}
    (hm : MeasurableSet D) (hb : Bornology.IsBounded D) (hq : D ⊆ quadrant) :
    ∀ᵐ γ ∂P, integer (N γ D) := by
  let S (k : ℕ) := {γ | N γ D = k}
  have hs (k) : MeasurableSet (S k) := measurableSet_eq_fun
    ((Measure.measurable_coe hm).comp h.read) measurable_const
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro k l hkl
    exact disjoint_left.mpr fun _ he hf => hkl (Nat.cast_injective (Eq.trans (Eq.symm he) hf))
  have hh (k : ℕ) : P (S k) = poisson (area D) k := by
    simpa [S] using h.counts Unit (fun _ => D) (fun _ => hm) (fun _ => hb)
      (fun _ => hq) (fun _ _ h => (h (Subsingleton.elim _ _)).elim) (fun _ => k)
  have he : P (⋃ k, S k) = 1 := by
    rw [measure_iUnion hd hs]
    simp_rw [hh]
    exact poisson_total (hb.measure_lt_top (μ := volume.prod volume)).ne
  have hz : P (⋃ k, S k)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion hs) (measure_ne_top _ _), he, measure_univ, tsub_self]
  exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun γ hγ =>
    mem_iUnion.mp (notMem_compl_iff.mp hγ)

end Raw

end Points

end CountingBounds.Hidden
end
