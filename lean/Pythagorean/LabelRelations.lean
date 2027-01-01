import Pythagorean.LabelWord
import Pythagorean.CrossPartners

/-!
# Matching preserves every integer relation and detects zero averages
-/

noncomputable section

namespace Pythagorean.Relations

open MeasureTheory Filter Set Cross Lines Components
open scoped ENNReal

variable {I J X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}


variable [StandardBorelSpace X] {π : Measure (Three X)} [IsProbabilityMeasure π]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]
  {a : Components.Order} {f g h : I → X → Circle}

theorem match_one : Match π a 1 1 1 := by
  refine ⟨measurable_one,measurable_one,measurable_one,1,Eventually.of_forall fun x => ?_⟩
  simp [productAt]

theorem word_match (he : ∀ i, Match π a (f i) (g i) (h i)) (w : FreeAbelianGroup I) :
    Match π a (word f w) (word g w) (word h w) := by
  induction w using FreeAbelianGroup.induction_on with
  | zero => rw [word_zero,word_zero,word_zero]; exact match_one
  | of i => rw [word_of,word_of,word_of]; exact he i
  | neg i ih =>
    rw [word_neg,word_neg,word_neg]
    simpa [Pi.inv_def] using (match_one.divide ih)
  | add s t hs ht =>
    rw [word_add,word_add,word_add]
    obtain ⟨hf,hg,hh,z,hz⟩ := hs
    obtain ⟨hF,hG,hH,y,hy⟩ := ht
    refine ⟨hf.mul hF,hg.mul hG,hh.mul hH,z*y,?_⟩
    filter_upwards [hz,hy] with x hx hx'
    rw [← hx,← hx']
    simp only [productAt,Pi.mul_apply]
    ac_rfl

theorem same_of_matches (hb : Pairs π b) (he : ∀ i, Match π a (f i) (g i) (h i)) :
    Same (b a.i) (b a.j) f g := by
  intro w
  have ht := word_match he w
  exact ⟨ht.flat_second hb,ht.turn.swap.flat_second hb⟩

def Pure (μ : Measure X) (f : I → X → Circle) :=
  ∀ w : FreeAbelianGroup I, phaseMean μ (word f w) ≠ 0 → Flat μ (word f w)

theorem pure_of_matches (hb : Pairs π b) (he : ∀ i, Match π a (f i) (g i) (h i)) :
    Pure (b a.i) f := by
  intro w hw
  obtain ⟨χ,hχ⟩ := (word_match he w).exact_first
  exact flat_of_average hb a hχ hw

end Pythagorean.Relations

