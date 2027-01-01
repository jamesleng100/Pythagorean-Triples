import Pythagorean.CrossLift
import Pythagorean.CrossTile

/-!
# Two couplings of the operators

For the first, fix the corner of the two parameter triples. For
the second, fix the two parameters on the opposite side. We need
no topology on the space of operators in either sampling argument.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {A B E H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X : Type} [MeasurableSpace X]
  {μ ν κ ρ : Measure X} {F : X → B →L[ℂ] A} {G : X → H →L[ℂ] E}
  {K : X → E →L[ℂ] A} {N : X → H →L[ℂ] B}

open Components

structure Coupling {X : Type} [MeasurableSpace X] (μ ν : Measure X) where
  law : Measure (X × X)
  [prob : IsProbabilityMeasure law]
  fst : MeasurePreserving Prod.fst law μ
  snd : MeasurePreserving Prod.snd law ν

attribute [instance] Coupling.prob

def Coupling.swap (c : Coupling μ ν) : Coupling ν μ where
  law := c.law.map Prod.swap
  fst := ⟨measurable_fst,(Measure.map_map measurable_fst measurable_swap).trans c.snd.map_eq⟩
  snd := ⟨measurable_snd,(Measure.map_map measurable_snd measurable_swap).trans c.fst.map_eq⟩
  prob := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable

theorem Coupling.swapped (c : Coupling μ ν) : MeasurePreserving Prod.swap c.law c.swap.law :=
  ⟨measurable_swap,rfl⟩

def IndependentPairs (μ ν κ ρ : Measure X) (F : X → B →L[ℂ] A) (G : X → H →L[ℂ] E)
    (K : X → E →L[ℂ] A) (N : X → H →L[ℂ] B) : Prop :=
  ∃ (r : Coupling μ ν) (s : Coupling κ ρ), ∀ᵐ p ∂r.law.prod s.law,
    Tile (F p.1.1) (G p.1.2) (K p.2.1) (N p.2.2)

def SharedPair (μ κ : Measure X) (F : X → B →L[ℂ] A) (G : X → H →L[ℂ] E)
    (K : X → E →L[ℂ] A) (N : X → H →L[ℂ] B) : Prop :=
  ∃ (y d : X) (s : Coupling μ κ), ∀ᵐ p ∂s.law, Tile (F p.1) (G y) (K p.2) (N d)

theorem IndependentPairs.transpose (h : IndependentPairs μ ν κ ρ F G K N) : IndependentPairs κ ρ μ ν K N F G := by
  obtain ⟨r,s,he⟩ := h
  exact ⟨s,r,(Measure.measurePreserving_swap.quasiMeasurePreserving.ae he).mono
    fun _ ht => ht.transpose⟩

variable [StandardBorelSpace X]

theorem SharedPair.transpose (h : SharedPair μ κ F G K N) : SharedPair κ μ K N F G := by
  obtain ⟨y,d,s,he⟩ := h
  refine ⟨d,y,s.swap,transfer_ae s.swapped ?_⟩
  exact he.mono fun _ ht => ht.transpose

theorem IndependentPairs.mixed (h : IndependentPairs μ ν κ ρ F G K N) :
    ∀ᵐ x ∂μ, ∀ᵐ x' ∂μ, ∀ᵐ c ∂κ, ∀ᵐ c' ∂κ,
      Commute (rel (F x) (F x')) (rel (K c) (K c')) := by
  obtain ⟨r,s,he⟩ := h
  have hh := Measure.ae_ae_of_ae_prod he
  refine transfer_ae r.fst ?_
  filter_upwards [hh] with p hp
  refine transfer_ae r.fst ?_
  filter_upwards [hh] with q hq
  refine transfer_ae s.fst ?_
  filter_upwards [hp,hq] with u hpu hqu
  refine transfer_ae s.fst ?_
  filter_upwards [hp,hq] with v hpv hqv
  exact hpu.commute hqu hpv hqv

theorem IndependentPairs.diagonal (h : IndependentPairs μ ν κ ρ F G K N) :
    ∀ᵐ x ∂μ, ∀ᵐ x' ∂μ, ∀ᵐ c ∂κ, Commute (rel (F x) (F x')) (rel (K c) (K c)) := by
  obtain ⟨r,s,he⟩ := h
  have hh := Measure.ae_ae_of_ae_prod he
  refine transfer_ae r.fst ?_
  filter_upwards [hh] with p hp
  refine transfer_ae r.fst ?_
  filter_upwards [hh] with q hq
  refine transfer_ae s.fst ?_
  filter_upwards [hp,hq] with u hpu hqu
  exact hpu.commute hqu hpu hqu

theorem SharedPair.relate (h : SharedPair μ κ F G K N) {P R : A →L[ℂ] A}
    (hf : ∀ᵐ x ∂μ, rel (F x) (F x) = P) (hk : ∀ᵐ c ∂κ, rel (K c) (K c) = R) :
    ∃ s : Coupling μ κ, ∀ᵐ p ∂s.law, ∀ᵐ q ∂s.law,
      rel (F p.1) (F q.1) * R = P * rel (K p.2) (K q.2) := by
  obtain ⟨y,d,s,he⟩ := h
  refine ⟨s,?_⟩
  filter_upwards [he,s.fst.quasiMeasurePreserving.ae hf] with p hp hp'
  filter_upwards [he,s.snd.quasiMeasurePreserving.ae hk] with q hq hq'
  rw [← hp',← hq']
  exact hp.link hq

end Pythagorean.Cross

