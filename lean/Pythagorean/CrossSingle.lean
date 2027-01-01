import Pythagorean.CrossSlot

/-!
# A column given just the parameter of a crossing row

We get the whole column law given the base of the shared cell.
Projecting this identity to the parameter of that column gives
the single-crossing identity from Section 8.
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory MeasurableSpace Set Relative Sating Successive

section One

variable {X Y Z : Type} {C : MeasurableSpace Z} {U : MeasurableSpace Y}
  [m : MeasurableSpace X] [n : MeasurableSpace Y] [k : MeasurableSpace Z]
  [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {ρ : Measure Z} {π : X → Y} {τ : X → Z}

theorem single_reverse (hu : U ≤ n) (hc : C ≤ k)
    (hp : MeasurePreserving π μ ν) (ht : MeasurePreserving τ μ ρ)
    (hl : PreservesLaw μ ν π (k.comap τ) U) (he : U.comap π = C.comap τ) :
    PreservesLaw μ ρ τ (n.comap π) C := by
  intro f hf hz A hA
  let g := hf.aestronglyMeasurable.mk f
  have hm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he' : f =ᵐ[ρ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hi := ht.integrable_comp_of_integrable (hf.congr he')
  have hg : Centered μ (U.comap π) (g ∘ τ) := by
    rw [he]
    rintro _ ⟨B,hB,rfl⟩
    have hh : (∫ v in B, g v ∂ρ) = 0 :=
      (integral_congr_ae (ae_restrict_of_ae he'.symm)).trans (hz B hB)
    rw [← ht.map_eq,setIntegral_map (hc _ hB) hm.aestronglyMeasurable ht.measurable.aemeasurable] at hh
    exact hh
  have he₁ : f ∘ τ =ᵐ[μ] g ∘ τ := ht.quasiMeasurePreserving.ae he'
  refine (integral_congr_ae (ae_restrict_of_ae he₁)).trans ?_
  exact reverse_test ht.measurable.comap_le hu hp hl hi
    (hm.comp (Measurable.of_comap_le le_rfl)) hg A hA

end One

namespace Good

variable {A : System} {P : Ultrafilter Five} {x : Three A.X} (h : Good A P x)

theorem single_law (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hsat : A.Sated P) (i k : Position) :
    PreservesLaw h.matrixLaw h.system.μ k.view (rowBase A P i) (A.U.comap i.view) := by
  obtain ⟨l,hl⟩ : ∃ l : Position, k ≠ l := by
    cases k
    · exact ⟨.second,by decide⟩
    · exact ⟨.first,by decide⟩
    · exact ⟨.first,by decide⟩
  have he : (axis A.X k).comap (row (X := A.X) i) = (axis A.X i).comap k.view := by
    simp only [axis,comap_comp,show k.view ∘ row (X := A.X) i = i.view ∘ k.view from funext (cell i k)]
  have hm := k.marginal (h.system.triple P)
  have hr := single_reverse (axis_le k) (axis_le i) ((h.project i).joining P) hm
    (h.raw_slot hsat i k) he
  exact weaken A.closed.1 hm (h.marginal i) (hr.restrict_base (comap_mono (A.Q_le P)))
    ((h.state_after_other hs hp hsat i hl).restrict_base (base_le _ _ _))

theorem single_posterior (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hsat : A.Sated P) (i k : Position) :
    ∀ᵐ t ∂h.matrixLaw, MeasurePreserving k.view (conditional h.matrixLaw (rowBase_le A P i) t)
      (conditional h.system.μ ((comap_mono A.closed.1).trans (axis_le i)) (k.view t)) :=
  project_kernel (rowBase_le A P i) ((comap_mono A.closed.1).trans (axis_le i))
    (k.marginal _) (cell_meas A P i k) (h.single_law hs hp hsat i k)

end Good
end Pythagorean.Components

