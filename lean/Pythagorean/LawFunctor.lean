import Pythagorean.LawAbove

/-!
# Relative closure is functorial

For the tower it suffices to treat maps intertwining the actions
everywhere. The projections from products have this property even
when consistency of the tower holds only almost surely.
-/

noncomputable section

namespace Pythagorean.Relative.Family

open Set Filter MeasureTheory MeasurableSpace
open scoped symmDiff

variable {X Y ι : Type} {U : MeasurableSpace X} {V : MeasurableSpace Y}
  [m : MeasurableSpace X] [n : MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {T : Action μ} {S : Action ν}
  {π : Y → X} {w : Family ι}

theorem Approximable.preimage (hp : MeasurePreserving π ν μ)
    (he : ∀ q y, π (S.T q y) = T.T q (π y))
    (hu : U ≤ m) (hm : Measurable[V,U] π)
    {A : Set X} (ha : Approximable T w U A) : Approximable S w V (π ⁻¹' A) := by
  refine ⟨hp.measurable ha.1,fun ε hε => ?_⟩
  obtain ⟨I,hI,ha'⟩ := ha.2 ε hε
  refine ⟨I,hI,?_⟩
  filter_upwards [ha'] with k hk
  obtain ⟨E,b,hE,hb,herr⟩ := hk
  refine ⟨fun i => π ⁻¹' E i,fun p => b p ∘ π,fun i => hp.measurable (hE i),
    fun p i => hm (hb p i),lt_of_eq_of_lt ?_ herr⟩
  refine (w.u k).mean_congr fun p _ => ?_
  let L := (T.T (w.r p) ⁻¹' A) ∆ select E (b p)
  have hl : MeasurableSet L := ((T.preserves _).measurable ha.1).symmDiff
    (select_measurable hE (fun i => hu _ (hb p i)))
  have eq : (S.T (w.r p) ⁻¹' (π ⁻¹' A)) ∆
      select (fun i => π ⁻¹' E i) (b p ∘ π) = π ⁻¹' L := by
    ext y
    simp only [L,mem_symmDiff,mem_preimage,he,select,mem_ofPred_eq,Function.comp_apply]
  rw [eq]
  exact congrArg ENNReal.toReal (hp.measure_preimage hl.nullMeasurableSet)

theorem factor_closed (hp : MeasurePreserving π ν μ)
    (he : ∀ q y, π (S.T q y) = T.T q (π y)) (hv : ClosedFactor S w V) :
    ClosedFactor T w (m ⊓ V.map π) := by
  refine ⟨inf_le_left,?_,?_⟩
  · intro q A ha
    refine ⟨(T.preserves q).measurable ha.1,?_⟩
    change MeasurableSet[V] (π ⁻¹' (T.T q ⁻¹' A))
    rw [show π ⁻¹' (T.T q ⁻¹' A) = S.T q ⁻¹' (π ⁻¹' A) by
      ext y; simp only [mem_preimage,he]]
    exact hv.2.1 q _ ha.2
  intro A ha
  exact ⟨ha.1,hv.2.2 _ (ha.preimage hp he inf_le_left (Measurable.of_le_map inf_le_right))⟩

theorem measurable_above (hp : MeasurePreserving π ν μ)
    (he : ∀ q y, π (S.T q y) = T.T q (π y)) (hu : U ≤ m) (hv : V ≤ n)
    (hm : Measurable[V,U] π) (w : Family ι) :
    Measurable[above S w V,above T w U] π := by
  have h₁ := over_closed hv S w
  have h₂ := factor_closed hp he h₁
  have h₃ : Measurable[above S w V,U] π := hm.mono le_over le_rfl
  exact Measurable.of_le_map ((over_le (le_inf hu h₃.le_map) h₂).trans inf_le_right)

end Pythagorean.Relative.Family

