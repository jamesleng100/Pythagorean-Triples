import Pythagorean.CodeApply
import Pythagorean.CodeCatalogue
import Pythagorean.CrossAlternative

/-!
# Comparing names across two positions

The scalar identity here concerns just two decoded phases. In
particular it does not require a field of projection operators.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

open scoped InnerProductSpace InnerProduct

theorem system_nonempty (A : System) : Nonempty A.X := by
  have h : ∀ᵐ _ ∂A.μ, True := Eventually.of_forall fun _ => trivial
  exact ⟨h.exists.choose⟩

def Separated (μ : Measure A.X) (c e : Name) : Prop :=
  c = e ∨ form μ (raw c) (raw e) = 0

theorem Separated.ball {μ : Measure A.X} [IsProbabilityMeasure μ] {c e : Name} {j : ℕ}
    (hs : Separated (A := A) μ c e) (hc : Valid μ c) (he : Valid μ e)
    (h₁ : Near μ j c) (h₂ : Near μ j e) : c = e := by
  letI := system_nonempty A
  rcases hs with h|h
  · exact h
  rw [form_eq (vector_ae μ c) (vector_ae μ e)] at h
  exact eq_in_ball hc he h₁ h₂ (Or.inr h)

theorem separated_meas {Y : Type} [MeasurableSpace Y] {ν : Y → Measure A.X}
    [∀ y, IsProbabilityMeasure (ν y)] (hν : Measurable ν)
    {c e : Y → Name} (hc : Measurable c) (he : Measurable e) :
    MeasurableSet {y | Separated (A := A) (ν y) (c y) (e y)} :=
  (measurableSet_eq_fun hc he).union (measurableSet_eq_fun
    (coeff_meas hν (f := fun y => raw (c y)) (g := fun y => raw (e y))
      (raw_meas hc) (raw_meas he)) measurable_const)

namespace Catalogue

variable (F : Catalogue A P)

def Compatible (d a : Components.Order) (y z : Three A.X) : Prop :=
  ∀ c e, F.available d y c → F.available a z e → Separated (A := A) (states A y d.i) c e

theorem compatible_meas (d a : Components.Order) :
    MeasurableSet {p : Three A.X × Three A.X | F.Compatible d a p.1 p.2} := by
  let R (p : Three A.X × Three A.X) := ∀ n m,
    Legal (fibre A P p.1) (states A p.1) d (F.read d n p.1) →
    Legal (fibre A P p.2) (states A p.2) a (F.read a m p.2) →
    Separated (A := A) (states A p.1 d.i) (F.read d n p.1).1 (F.read a m p.2).1
  have h (p : Three A.X × Three A.X) : F.Compatible d a p.1 p.2 ↔ R p := by
    constructor
    · exact fun h n m hn hm => h _ _ ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    rintro h _ _ ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    exact h n m hn hm
  simp only [h,R]
  refine all_meas fun n => all_meas fun m =>
    imp_meas (measurable_fst (F.legal_meas d n)) (imp_meas (measurable_snd (F.legal_meas a m)) ?_)
  exact separated_meas (A := A) (ν := fun p : Three A.X × Three A.X => states A p.1 d.i)
    ((state A).measurable.comp ((view_meas d.i).comp measurable_fst))
    (((F.measurable d n).comp measurable_fst).fst) (((F.measurable a m).comp measurable_snd).fst)

theorem compatible_of_meet {d a : Components.Order} {y z : Three A.X}
    (h : Meet A P a.i d.i y z) : F.Compatible d a y z := by
  letI := system_nonempty A
  intro c e hc he
  obtain ⟨hc₁,hc₂⟩ := F.sound hc
  obtain ⟨he₁,he₂⟩ := F.sound he
  obtain ⟨t,σ,hσ,hs,h₁,h₂,rfl⟩ := h
  letI : IsProbabilityMeasure σ := hσ
  rw [h₁] at hc₂
  rw [h₂,on_row] at hc₁ ⊢
  rcases two_exact hs a d hc₂ he₂ with h|h
  · exact Or.inl (hc₁.unique he₁ h)
  exact Or.inr ((form_eq (vector_ae _ c) (vector_ae _ e)).trans h)

theorem pair_compatible (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (d a : Components.Order) :
    ∀ᵐ x ∂A.μ, ∀ᵐ y ∂drawLaw A P d.i x, ∀ᵐ z ∂drawLaw A P a.i x,
      F.Compatible d a y z :=
  crossing_test hs hp hc a.i d.i (R := F.Compatible d a) (F.compatible_meas d a)
    (Eventually.of_forall fun _ _ h => F.compatible_of_meet h)

end Catalogue
end Pythagorean.Codes

