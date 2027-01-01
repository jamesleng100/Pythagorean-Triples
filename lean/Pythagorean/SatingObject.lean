import Pythagorean.LawJoining
import Pythagorean.LawFunctor

/-!
# The objects and maps in the weighted extension argument
-/

noncomputable section

namespace Pythagorean.Sating

open MeasureTheory Filter Joint Successive Sieve Relative TopologicalSpace

structure System where
  X : Type
  U : MeasurableSpace X
  [m : MeasurableSpace X]
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [metr : MetrizableSpace X]
  [borel : BorelSpace X]
  [standard : StandardBorelSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  T : Action μ
  closed : Family.ClosedFactor T secondFamily U
  ergodic : Invariant.JointlyErgodic T.T μ

attribute [instance] System.m System.top System.compact System.metr System.borel
  System.standard System.prob

def System.triple (A : System) (P : Ultrafilter Five) : Joining A.μ :=
  (exists_weighted_joining A.T weights P).choose

theorem System.lim (A : System) (P : Ultrafilter Five) :
    WeightedLimit A.T weights P (A.triple P) :=
  (exists_weighted_joining A.T weights P).choose_spec.1

abbrev System.Q (A : System) (P : Ultrafilter Five) :=
  (A.lim P).enlarged A.U

structure Factor (A B : System) where
  π : B.X → A.X
  mp : MeasurePreserving π B.μ A.μ
  eqv : ∀ q y, π (B.T.T q y) = A.T.T q (π y)
  base : Measurable[B.U,A.U] π
  law : PreservesLaw B.μ A.μ π B.U A.U

namespace Factor

variable {A B C : System}

def refl (A : System) : Factor A A where
  π := id
  mp := MeasurePreserving.id _
  eqv _ _ := rfl
  base := measurable_id
  law _ _ h := h

def trans (f : Factor A B) (g : Factor B C) : Factor A C where
  π := f.π ∘ g.π
  mp := f.mp.comp g.mp
  eqv q y := by simp only [Function.comp_apply,g.eqv,f.eqv]
  base := f.base.comp g.base
  law h hh hz := g.law (h ∘ f.π) (f.mp.integrable_comp_of_integrable hh) (f.law h hh hz)

theorem joining (f : Factor A B) (P : Ultrafilter Five) :
    MeasurePreserving (tripleMap f.π) (B.triple P).law (A.triple P).law :=
  (B.lim P).factor (A.lim P) f.mp (fun q => Eventually.of_forall (f.eqv q))

theorem boxes (f : Factor A B) : Measurable[boxSpace B.U,boxSpace A.U] (tripleMap f.π) := by
  apply Measurable.of_le_map
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨L,M,N,hl,hm,hn,rfl⟩
  change MeasurableSet[boxSpace B.U] (tripleMap f.π ⁻¹' (L ×ˢ (M ×ˢ N)))
  exact MeasurableSpace.measurableSet_generateFrom ⟨_,_,_,f.base hl,f.base hm,f.base hn,rfl⟩

theorem enlarged (f : Factor A B) (P : Ultrafilter Five) :
    Measurable[B.Q P,A.Q P] (tripleMap f.π) := by
  refine Family.measurable_above (T := (A.lim P).action) (S := (B.lim P).action)
    (f.joining P) ?_ (box_le A.closed.1) (box_le B.closed.1) f.boxes secondFamily
  intro q x
  change tripleMap f.π (tripleMap (B.T.T q) x) = tripleMap (A.T.T q) (tripleMap f.π x)
  simp only [tripleMap,left,mid,right,f.eqv]

end Factor
end Pythagorean.Sating

