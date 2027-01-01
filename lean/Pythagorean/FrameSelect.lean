import Pythagorean.CrossLift

/-!
# A measurable right inverse on a set of full image measure

Disintegrate the graph of the map, represent its kernel with a
uniform random seed, and use Fubini to fix one seed. The section
may be required to land in an arbitrary prescribed conull set.
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ProbabilityTheory unitInterval

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem typical_set {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ ∀ x ∈ S, p x := by
  let E := {x | ¬ p x}
  refine ⟨(toMeasurable μ E)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · have he : μ (toMeasurable μ E) = 0 := (measure_toMeasurable E).trans (ae_iff.mp h)
    simpa only [ae_iff,mem_compl_iff,not_not,setOf_mem_eq] using he
  intro x hx
  by_contra hn
  exact hx (subset_toMeasurable μ E hn)

variable [StandardBorelSpace X] [StandardBorelSpace Y]

theorem select_kernel [IsProbabilityMeasure ν] [Nonempty X]
    (K : Kernel Y X) [IsMarkovKernel K] {p : Y × X → Prop}
    (h : ∀ᵐ w ∂ν ⊗ₘ K, p w) : ∃ f : Y → X, Measurable f ∧ ∀ᵐ y ∂ν, p (y,f y) := by
  obtain ⟨S,hS,hs,ht⟩ := typical_set h
  obtain ⟨f,hf,he⟩ := K.exists_measurable_map_eq_unitInterval
  have hm : MeasurableSet {w : Y × I | (w.1,f w.1 w.2) ∈ S} :=
    (measurable_fst.prodMk hf) hS
  have hh : ∀ᵐ y ∂ν, ∀ᵐ t ∂(volume : Measure I), (y,f y t) ∈ S := by
    filter_upwards [Measure.ae_ae_of_ae_compProd hs] with y hy
    have hp : MeasurePreserving (f y) volume (K y) :=
      ⟨hf.comp (measurable_const.prodMk measurable_id),he y⟩
    exact hp.quasiMeasurePreserving.ae hy
  obtain ⟨t,ht'⟩ := ((Measure.ae_ae_comm hm).mp hh).exists
  exact ⟨fun y => f y t,hf.comp (measurable_id.prodMk measurable_const),
    ht'.mono fun _ hy => ht _ hy⟩

variable [IsProbabilityMeasure μ] {π : X → Y}

theorem right_inverse_ae (hp : MeasurePreserving π μ ν) {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ f : Y → X, Measurable f ∧ ∀ᵐ y ∂ν, π (f y) = y ∧ p (f y) := by
  letI : Nonempty X := ⟨h.exists.choose⟩
  let g : X → Y × X := fun x => (π x,x)
  have hg : Measurable g := hp.measurable.prodMk measurable_id
  let ρ := μ.map g
  have hf : ρ.fst = ν := (Measure.map_map measurable_fst hg).trans hp.map_eq
  have hs : MeasurePreserving Prod.snd ρ μ :=
    ⟨measurable_snd,(Measure.map_map measurable_snd hg).trans Measure.map_id⟩
  have he : ∀ᵐ z ∂ρ, π z.2 = z.1 :=
    (ae_map_iff hg.aemeasurable
      (measurableSet_eq_fun (hp.measurable.comp measurable_snd) measurable_fst)).mpr
        (Eventually.of_forall fun _ => rfl)
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hg.aemeasurable
  rw [← hf]
  refine select_kernel (p := fun w => π w.2 = w.1 ∧ p w.2) ρ.condKernel ?_
  rw [ρ.disintegrate ρ.condKernel]
  exact he.and (hs.quasiMeasurePreserving.ae h)

end Pythagorean.Components

