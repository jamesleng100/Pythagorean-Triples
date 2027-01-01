import Pythagorean.CrossExact
import Pythagorean.CrossFinish
import Pythagorean.CrossEliminate

/-!
# Comparing the two exact line systems at an intersection

A line of the row either belongs to the column system or is
perpendicular to the entire column-active space.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

open Lines ContinuousLinearMap


def phases (π₀ : Measure (Three X)) [IsProbabilityMeasure π₀] (a : Components.Order) (ν : Measure X)
    [IsProbabilityMeasure ν] : Set (Space ν) :=
  {v | ∃ h : X → Circle, ∃ he : Exact π₀ a h, v = circ ν he.meas}

variable {a : Components.Order} {h g : X → Circle}

theorem Exact.change (p : Pairs π₀ b) (e : Exact π₀ a g) (hh : Measurable h)
    (he : UnitMultiple (circ (b a.i) hh) (circ (b a.i) e.meas)) : Exact π₀ a h := by
  obtain ⟨z,hz⟩ := (multiple_iff hh e.meas).mp he
  obtain ⟨χ,_,hχ,θ,hθ,h₁⟩ := e
  refine ⟨fun x => z * χ x,hh,measurable_const.mul hχ,θ,hθ,?_⟩
  filter_upwards [h₁,(p.marginal a.i).quasiMeasurePreserving.ae hz] with t ht hs
  rw [div_eq_iff_eq_mul.mp hs,ht,mul_assoc]

theorem Exact.in_active (p : Pairs π₀ b) (e : Exact π₀ a h) :
    circ (b a.i) e.meas ∈ tested π₀ b a := by
  obtain ⟨χ,he⟩ := e
  exact relation_active p a he

end Pythagorean.Cross

namespace Pythagorean.Cross

open Filter MeasureTheory MeasurableSpace Relative Set

variable {X : Type} [m : MeasurableSpace X]
  {μ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {u : Position → Position → Measure X}
  [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (r i)]
  [∀ k, IsProbabilityMeasure (c k)] [∀ i k, IsProbabilityMeasure (u i k)]

open Components Lines ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

variable [StandardBorelSpace X]
variable (s : Crossing μ r c u)
include s

theorem orphan (a b : Components.Order) {w : Space (u a.i b.i)}
    (h₁ : w ∈ tested (r a.i) (u a.i) b)
    (hw : ∀ h : X → Circle, ∀ hh : Measurable h, Exact (c b.i) a h → Exact (r a.i) b h →
      ⟪circ (u a.i b.i) hh,w⟫_ℂ = 0) :
    w ∈ (tested (c b.i) (fun i => u i b.i) a)ᗮ := by
  let V := {v : Space (u a.i b.i) | ∃ h : X → Circle, ∃ he : Exact (c b.i) a h,
    Exact (r a.i) b h ∧ v = circ (u a.i b.i) he.meas}
  refine eliminate _ _ (intersection_commutes s a b) (V := V) ?_ ?_ h₁ ?_
  · rintro _ ⟨h,he,_,rfl⟩
    exact Exact.in_active (s.col_pairs b.i) he
  · intro v hv h₀ ht
    exact intersection_total s a b hv h₀ fun h _ he hg => ht _ ⟨h,he,hg,rfl⟩
  rintro _ ⟨h,he,hg,rfl⟩
  exact hw h he.meas he hg

theorem exact_or_orthogonal (a b : Components.Order) {h : X → Circle} (e : Exact (r a.i) b h) :
    Exact (c b.i) a h ∨ circ (u a.i b.i) e.meas ∈
      (tested (c b.i) (fun i => u i b.i) a)ᗮ := by
  by_cases he : Exact (c b.i) a h
  · exact Or.inl he
  right
  apply orphan s a b (Exact.in_active (s.row_pairs a.i) e)
  intro g _ eg eg'
  rcases exact_dichotomy (s.row_pairs a.i) e eg' with hm|ho
  · exact (he (Exact.change (s.col_pairs b.i) eg e.meas hm)).elim
  exact inner_eq_zero_symm.mp ho

theorem two_exact (a b : Components.Order) {h g : X → Circle}
    (e : Exact (r a.i) b h) (f : Exact (c b.i) a g) :
    UnitMultiple (circ (u a.i b.i) e.meas) (circ (u a.i b.i) f.meas) ∨
      ⟪circ (u a.i b.i) e.meas,circ (u a.i b.i) f.meas⟫_ℂ = 0 := by
  rcases exact_or_orthogonal s a b e with he|ho
  · exact exact_dichotomy (s.col_pairs b.i) he f
  exact Or.inr ((Submodule.mem_orthogonal' _ _).mp ho _ (Exact.in_active (s.col_pairs b.i) f))

end Pythagorean.Cross

