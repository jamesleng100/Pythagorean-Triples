import Pythagorean.CodePartner

/-!
# Changing the order of a normalized match
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

open Cross Metric
open scoped InnerProductSpace InnerProduct

variable {μ : Measure X} [IsProbabilityMeasure μ] {h g : X → Circle}
open Components

variable {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
    {a : Components.Order} {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]
    {t s : Tuple}

def rotate (t : Tuple) : Tuple := (t.2.1,t.2.2,t.1)
def flipLast (t : Tuple) : Tuple := (t.1,t.2.2,t.2.1)
def reorder (a : Components.Order) (t : Tuple) : Tuple := (a.i.view t,a.j.view t,a.k.view t)

theorem Legal.turn (ht : Legal π₀ b a t) : Legal π₀ b a.turn (rotate t) :=
  ⟨ht.2.1,ht.2.2.1,ht.1,ht.matched.turn⟩

theorem Legal.swap (ht : Legal π₀ b a t) : Legal π₀ b a.swap (flipLast t) :=
  ⟨ht.1,ht.2.2.1,ht.2.1,ht.matched.swap⟩

theorem Legal.natural (ht : Legal π₀ b a t) :
    ∃ v, Legal π₀ b Components.Order.natural v ∧ Codes.reorder a v = t := by
  obtain ⟨i,j,k,ij,ik,jk⟩ := a
  cases i <;> cases j <;> cases k <;> try contradiction
  · exact ⟨_,ht,rfl⟩
  · exact ⟨_,ht.swap,rfl⟩
  · exact ⟨_,ht.swap.turn.turn,rfl⟩
  · exact ⟨_,ht.turn.turn,rfl⟩
  · exact ⟨_,ht.turn,rfl⟩
  exact ⟨_,ht.swap.turn,rfl⟩

theorem Legal.reorder (ht : Legal π₀ b Components.Order.natural t) (d : Components.Order) :
    Legal π₀ b d (Codes.reorder d t) := by
  obtain ⟨i,j,k,ij,ik,jk⟩ := d
  cases i <;> cases j <;> cases k <;> try contradiction
  · exact ht
  · exact ht.swap
  · exact ht.turn.swap
  · exact ht.turn
  · exact ht.turn.turn
  exact ht.turn.turn.swap

def leading : Position → Components.Order
  | .first => Components.Order.natural
  | .second => Components.Order.natural.turn
  | .third => Components.Order.natural.turn.turn

@[simp] theorem leading_i (i : Position) : (leading i).i = i := by cases i <;> rfl

theorem Legal.at_view (ht : Legal π₀ b Components.Order.natural t) (i : Position) :
    Valid (b i) (i.view t) ∧ Exact π₀ (leading i) (decode (i.view t)) := by
  have hv := ht.reorder (leading i)
  have hh := hv.matched.exact_first
  have h := hv.1
  unfold Codes.reorder at h hh
  simp only [leading_i] at h hh
  exact ⟨h,hh⟩

theorem Legal.eq_of_view (p : Pairs π₀ b) (ht : Legal π₀ b Components.Order.natural t)
    (hs : Legal π₀ b Components.Order.natural s) {i : Position} (he : i.view t = i.view s) :
    t = s := by
  have h : UnitMultiple (vector (b (leading i).i) (Codes.reorder (leading i) t).1)
      (vector (b (leading i).i) (Codes.reorder (leading i) s).1) := by
    refine ⟨1,?_⟩
    simp only [Codes.reorder,leading_i,he,Circle.coe_one,one_smul]
  have hh := Legal.unique p (ht.reorder (leading i)) (hs.reorder (leading i)) h
  cases i
  · exact hh
  · exact congrArg rotate (congrArg rotate hh)
  exact congrArg rotate hh

end Pythagorean.Codes

