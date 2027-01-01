import Pythagorean.CodePartner

/-!
# A measurable countable enumeration of the exact triples

The first member is required to lie in a specified small ball.
After anchoring this is a Borel relation with at most one solution.
Some entries in the sequence can fail the legality test. Every
legal triple occurs.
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

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {ρ : Measure Y}

theorem select_ae {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {r : Y → Z → Prop} (hm : MeasurableSet {p : Y × Z | r p.1 p.2})
    (hu : ∀ᵐ y ∂ρ, ∀ z z', r y z → r y z' → z = z') :
    ∃ f : Y → Z, Measurable f ∧ ∀ᵐ y ∂ρ, ∀ z, r y z → f y = z := by
  let V := {y | ¬ ∀ z z', r y z → r y z' → z = z'}
  let W := toMeasurable ρ V
  have hv : ρ V = 0 := ae_iff.mp hu
  have hw : ρ W = 0 := (measure_toMeasurable V).trans hv
  have hw' : ∀ᵐ y ∂ρ, y ∉ W := by simpa only [ae_iff,not_not,setOf_mem_eq] using hw
  have hm' : MeasurableSet {p : Y × Z | p.1 ∉ W ∧ r p.1 p.2} :=
    (measurable_fst (measurableSet_toMeasurable ρ V).compl).inter hm
  have he (y : Y) (hy : y ∉ W) : ∀ z z', r y z → r y z' → z = z' := by
    by_contra hn
    exact hy (subset_toMeasurable ρ V hn)
  obtain ⟨f,hf,h⟩ := select_unique (r := fun y z => y ∉ W ∧ r y z) hm'
    (fun y z z' h₁ h₂ => he y h₁.1 z z' h₁.2 h₂.2)
  exact ⟨f,hf,hw'.mono fun y hy z hz => h y z ⟨hy,hz⟩⟩

variable {ν : Y → Measure (Three X)} [∀ y, IsProbabilityMeasure (ν y)]
    {d : Y → Position → Measure X} [∀ y i, IsProbabilityMeasure (d y i)]

theorem select_ball (hν : Measurable ν) (hd : ∀ i, Measurable (fun y => d y i))
    (hp : ∀ᵐ y ∂ρ, Pairs (ν y) (d y)) (a : Components.Order) (j : ℕ) :
    ∃ F : Y → Tuple, Measurable F ∧
      ∀ᵐ y ∂ρ, ∀ e, Legal (ν y) (d y) a e → Near (d y a.i) j e.1 → F y = e := by
  let R := fun y e => Legal (ν y) (d y) a e ∧ Near (d y a.i) j e.1
  have hm : MeasurableSet {p : Y × Tuple | R p.1 p.2} := by
    have h₁ : MeasurableSet {p : Y × Tuple | Legal (ν p.1) (d p.1) a p.2} :=
      match_meas (ν := fun p : Y × Tuple => ν p.1) (b := fun p => d p.1)
        (hν.comp measurable_fst) (fun i => (hd i).comp measurable_fst) a measurable_snd
    exact h₁.inter (near_meas (ν := fun p : Y × Tuple => d p.1 a.i)
      ((hd a.i).comp measurable_fst) measurable_snd.fst j)
  obtain ⟨F,hF,he⟩ := select_ae (r := R) hm (hp.mono fun _ hy _ _ h₁ h₂ =>
    Legal.ball hy h₁.1 h₂.1 h₁.2 h₂.2)
  exact ⟨F,hF,he.mono fun _ hy e h₁ h₂ => hy e ⟨h₁,h₂⟩⟩

theorem list_matches (hν : Measurable ν) (hd : ∀ i, Measurable (fun y => d y i))
    (hp : ∀ᵐ y ∂ρ, Pairs (ν y) (d y)) (a : Components.Order) :
    ∃ F : ℕ → Y → Tuple, (∀ n, Measurable (F n)) ∧
      ∀ᵐ y ∂ρ, ∀ e, Legal (ν y) (d y) a e → ∃ n, F n y = e := by
  choose F hF he using select_ball hν hd hp a
  refine ⟨F,hF,?_⟩
  filter_upwards [ae_all_iff.mpr he] with y hy e h
  obtain ⟨n,hn⟩ := ball_exists (d y a.i) e.1
  exact ⟨n,hy n e h hn⟩

end Pythagorean.Codes

