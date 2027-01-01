import Pythagorean.CountingLift

/-!
# The counting lift of a finite base is sigma finite

Each first occurrence gives a measurable sheet of mass at most
that of the base. The complement of their union is null.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y I J : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] [MeasurableSpace J] [StandardBorelSpace I] [StandardBorelSpace J]

namespace Enumeration

variable (b : Enumeration X I) (μ : Measure X)

def front (n : ℕ) : Set (X × I) := {p | p.1 ∈ b.domain n ∧ b.read n p.1 = p.2}

theorem front_meas (n : ℕ) : MeasurableSet (b.front n) :=
  (measurable_fst (b.domain_meas n)).inter
    (measurableSet_eq_fun ((b.meas n).comp measurable_fst) measurable_snd)

theorem front_mem (n : ℕ) {x : X} (hx : x ∈ b.domain n) : b.graph n x ∈ b.front n := ⟨hx,rfl⟩

theorem front_mass (n : ℕ) : b.lift μ (b.front n) = μ (b.domain n) := by
  rw [lift,Measure.sum_apply _ (b.front_meas n)]
  rw [tsum_eq_single n]
  · rw [Measure.map_apply (b.graph_meas n) (b.front_meas n),
      Measure.restrict_apply ((b.graph_meas n) (b.front_meas n)),inter_eq_self_of_subset_right]
    exact fun _ hx => b.front_mem n hx
  intro m hm
  rw [Measure.map_apply (b.graph_meas m) (b.front_meas n),
    Measure.restrict_apply ((b.graph_meas m) (b.front_meas n))]
  have he : b.graph m ⁻¹' b.front n ∩ b.domain m = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨⟨hn,h⟩,hx⟩
    exact hm (b.unique hx hn h.symm)
  rw [he,measure_empty]

theorem covered : ∀ᵐ p ∂b.lift μ, p ∈ ⋃ n, b.front n := by
  rw [lift,Measure.ae_sum_iff]
  intro n
  refine (ae_map_iff (b.graph_meas n).aemeasurable (MeasurableSet.iUnion b.front_meas)).mpr ?_
  filter_upwards [ae_restrict_mem (b.domain_meas n)] with x hx
  exact mem_iUnion.mpr ⟨n,b.front_mem n hx⟩

instance sigma_finite [IsFiniteMeasure μ] : SigmaFinite (b.lift μ) := by
  let S := (⋃ n, b.front n)ᶜ
  have hs : b.lift μ S = 0 := ae_iff.mp (b.covered μ)
  refine ⟨⟨⟨fun n => b.front n ∪ S,fun _ => trivial,?_,?_⟩⟩⟩
  · intro n
    refine (measure_union_le _ _).trans_lt ?_
    rw [b.front_mass μ n,hs,add_zero]
    exact measure_lt_top _ _
  ext p
  simp only [mem_iUnion,mem_union,S,mem_compl_iff,mem_univ,iff_true]
  by_cases h : ∃ n, p ∈ b.front n
  · obtain ⟨n,hn⟩ := h
    exact ⟨n,Or.inl hn⟩
  exact ⟨0,Or.inr h⟩

end Enumeration
end Pythagorean

