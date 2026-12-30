import Pythagorean.Universal

/-!
# Invariance of the limit joining and the opposite pair
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set

variable {V ι : Type} [MeasurableSpace V] {ν : Measure V} {S : Action ν}
  {u : ι → Weights} {F : Filter ι} [F.NeBot] {J : Joining ν}

def WeightedLimit.action (h : WeightedLimit S u F J) : Action J.law where
  T q := tripleMap (S.T q)
  one t := by simp [tripleMap,S.one,left,Pythagorean.mid,right]
  mul a b t := by simp [tripleMap,S.mul,left,Pythagorean.mid,right]
  preserves q := h.factor h (S.preserves q) (fun a =>
    Eventually.of_forall fun v => by rw [← S.mul, ← S.mul,mul_comm])

omit [F.NeBot] in
theorem WeightedLimit.firstLimit (h : WeightedLimit S u F J)
    {A : Set V} (ha : MeasurableSet A) (hi : J.FirstIndependent A) :
    FirstLimit S u F A := by
  intro B hb
  have ht := (h.real_block ha hb).sub ((h.real_block MeasurableSet.univ hb).const_mul
    (ν.real A))
  have he : J.law.real (block A B) = ν.real A * J.law.real (block univ B) := by
    unfold Measure.real
    rw [hi B hb, ENNReal.toReal_mul]
  rwa [he,sub_self] at ht

namespace Joining

def opposite (J : Joining ν) : Measure (V × V) := J.law.map Prod.snd

instance (J : Joining ν) : IsProbabilityMeasure J.opposite :=
  Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

theorem pair_proj (J : Joining ν) : MeasurePreserving Prod.snd J.law J.opposite :=
  ⟨measurable_snd,rfl⟩

end Joining

def WeightedLimit.pairAction (h : WeightedLimit S u F J) : Action J.opposite where
  T q := Prod.map (S.T q) (S.T q)
  one t := by simp [Prod.map,S.one]
  mul a b t := by simp [Prod.map,S.mul]
  preserves q := by
    have hm : Measurable (Prod.map (S.T q) (S.T q)) :=
      ((S.preserves q).measurable.comp measurable_fst).prodMk
        ((S.preserves q).measurable.comp measurable_snd)
    refine ⟨hm,?_⟩
    unfold Joining.opposite
    rw [Measure.map_map hm measurable_snd]
    change J.law.map (Prod.snd ∘ h.action.T q) = _
    rw [← Measure.map_map measurable_snd (h.action.preserves q).measurable,
      (h.action.preserves q).map_eq]

end Pythagorean
