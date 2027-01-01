import Pythagorean.CrossMatch

/-!
# Uniqueness of the partners of an exact line
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

open Lines ContinuousLinearMap


variable {a : Components.Order} {f g h F G H : X → Circle}

theorem Match.divide (e : Match π₀ a f g h) (d : Match π₀ a F G H) :
    Match π₀ a (fun x => f x / F x) (fun x => g x / G x) (fun x => h x / H x) := by
  obtain ⟨hf,hg,hh,z,hz⟩ := e
  obtain ⟨hF,hG,hH,w,hw⟩ := d
  refine ⟨hf.div hF,hg.div hG,hh.div hH,z/w,?_⟩
  filter_upwards [hz,hw] with t ht hu
  rw [← ht,← hu]
  simp only [productAt,mul_div_mul_comm]

theorem Match.flat_second (p : Pairs π₀ b) (e : Match π₀ a f g h) (hf : Flat (b a.i) f) :
    Flat (b a.j) g := by
  obtain ⟨w,hw⟩ := hf
  obtain ⟨z,hz⟩ := e.2.2.2
  have he : ∀ᵐ t ∂π₀, g (a.j.view t) = z / (w * h (a.k.view t)) := by
    filter_upwards [hz,(p.marginal a.i).quasiMeasurePreserving.ae hw] with t ht hu
    symm
    rw [← ht,productAt,hu,div_eq_iff_eq_mul]
    ac_rfl
  obtain ⟨v,hv⟩ := const_equal (p a.j a.k a.jk) (f := g) (g := fun x => z / (w * h x)) he
  exact ⟨v,transfer_ae (p.marginal a.j) hv⟩

theorem Match.partners (p : Pairs π₀ b) (e : Match π₀ a f g h) (d : Match π₀ a F G H)
    (he : UnitMultiple (circ (b a.i) e.1) (circ (b a.i) d.1)) :
    UnitMultiple (circ (b a.j) e.2.1) (circ (b a.j) d.2.1) ∧
      UnitMultiple (circ (b a.k) e.2.2.1) (circ (b a.k) d.2.2.1) := by
  have hf := (multiple_iff e.1 d.1).mp he
  have hm := e.divide d
  exact ⟨(multiple_iff e.2.1 d.2.1).mpr (Match.flat_second p hm hf),
    (multiple_iff e.2.2.1 d.2.2.1).mpr (Match.flat_second p hm.swap hf)⟩

end Pythagorean.Cross

