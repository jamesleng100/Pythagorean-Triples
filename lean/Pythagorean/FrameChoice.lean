import Pythagorean.FrameSelect
import Pythagorean.CodeBorel

/-!
# Reading a permutation of countably many labels without a Borel structure on the group

The two lists of names take values in a standard Borel space. On a
full-measure Borel set of pairs of lists a match exists, and injectivity
of the first list determines the values of every coordinate of any match.
-/

noncomputable section

namespace Pythagorean.Frames

open Components Filter MeasureTheory Set

variable {X Y I L : Type} [m : MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] [Countable I] [One L]
  {μ : Measure X} [IsProbabilityMeasure μ] {U : MeasurableSpace X}

theorem choose_permutations (hu : U ≤ m) (a : L → I → I) {f z : X → I → Y}
    (hf : ∀ i, Measurable[U,inferInstance] (fun x => f x i))
    (hz : ∀ i, Measurable[U,inferInstance] (fun x => z x i))
    (h : ∀ᵐ x ∂μ, Function.Injective (f x) ∧ ∃ g, ∀ i, f x (a g i) = z x i) :
    ∃ g : X → L, (∀ i j, MeasurableSet[U] {x | a (g x) i = j}) ∧
      ∀ᵐ x ∂μ, ∀ i, f x (a (g x) i) = z x i := by
  classical
  let r (x : X) := (f x,z x)
  have hr : Measurable[U,inferInstance] r := by
    letI : MeasurableSpace X := U
    exact (measurable_pi_lambda _ hf).prodMk (measurable_pi_lambda _ hz)
  letI : MeasurableSpace X := m
  have hp : MeasurePreserving r μ (μ.map r) := ⟨hr.mono hu le_rfl,rfl⟩
  have hs : ∀ᵐ w ∂μ.map r, Function.Injective w.1 ∧ ∃ g, ∀ i, w.1 (a g i) = w.2 i := by
    filter_upwards [image_ae hp h] with w hw
    obtain ⟨x,rfl,hx⟩ := hw
    exact hx
  obtain ⟨S,hS,ht,he⟩ := typical_set hs
  let g (x : X) := if hx : r x ∈ S then (he _ hx).2.choose else 1
  have hg (x : X) (hx : r x ∈ S) : ∀ i, f x (a (g x) i) = z x i := by
    unfold g
    rw [dif_pos hx]
    exact (he _ hx).2.choose_spec
  refine ⟨g,fun i j => ?_,(hp.quasiMeasurePreserving.ae ht).mono hg⟩
  have heq : {x | a (g x) i = j} =
      (r ⁻¹' S ∩ {x | z x i = f x j}) ∪ ((r ⁻¹' S)ᶜ ∩ {x | a 1 i = j}) := by
    ext x
    by_cases hx : r x ∈ S
    · simp only [mem_setOf_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_preimage,hx,
        not_true_eq_false,false_and,or_false,true_and,← hg x hx i]
      exact ⟨fun h => congrArg (f x) h,fun h => (he _ hx).1 h⟩
    simp [g,hx]
  rw [heq]
  letI : MeasurableSpace X := U
  exact ((hr hS).inter (measurableSet_eq_fun (hz i) (hf j))).union
    ((hr hS).compl.inter (MeasurableSet.const _))

end Pythagorean.Frames

