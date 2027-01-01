import Pythagorean.CodeMatch
import Pythagorean.CrossPartners

/-!
# Each ball selects at most one entire triple of normalized names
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

theorem Legal.matched (e : Legal π₀ b a t) :
    Match π₀ a (decode t.1) (decode t.2.1) (decode t.2.2) := e.2.2.2

theorem Legal.unique (p : Pairs π₀ b) (e : Legal π₀ b a t) (d : Legal π₀ b a s)
    (he : UnitMultiple (vector (b a.i) t.1) (vector (b a.i) s.1)) : t = s := by
  obtain ⟨hg,hh⟩ := Match.partners p e.matched d.matched he
  exact Prod.ext (e.1.unique d.1 he)
    (Prod.ext (e.2.1.unique d.2.1 hg) (e.2.2.1.unique d.2.2.1 hh))

theorem Legal.ball (p : Pairs π₀ b) (e : Legal π₀ b a t) (d : Legal π₀ b a s) {j : ℕ}
    (ht : Near (b a.i) j t.1) (hs : Near (b a.i) j s.1) : t = s := by
  have he := eq_in_ball e.1 d.1 ht hs
    (exact_dichotomy p e.matched.exact_first d.matched.exact_first)
  refine Legal.unique p e d ⟨1,?_⟩
  rw [he,Circle.coe_one,one_smul]

theorem legal_of_exact (p : Pairs π₀ b) (e : Exact π₀ a h) :
    ∃ t, Legal π₀ b a t ∧ UnitMultiple (vector (b a.i) t.1) (circ (b a.i) e.meas) := by
  obtain ⟨f,g,he⟩ := exact_match e
  obtain ⟨x,hx,he₁⟩ := name_line (b a.i) he.1
  obtain ⟨y,hy,he₂⟩ := name_line (b a.j) he.2.1
  obtain ⟨z,hz,he₃⟩ := name_line (b a.k) he.2.2.1
  exact ⟨(x,y,z),⟨hx,hy,hz,Match.change p he (decode_single x) (decode_single y)
    (decode_single z) he₁ he₂ he₃⟩,he₁⟩

end Pythagorean.Codes

