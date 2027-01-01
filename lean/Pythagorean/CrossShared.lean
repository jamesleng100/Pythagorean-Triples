import Pythagorean.CrossAround
import Pythagorean.CrossSample
import Pythagorean.CrossSpread

/-!
# The coupling obtained by fixing the opposite parameters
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


variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [StandardBorelSpace X]
  {σ : Measure Ω} [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
  {x y c d : Ω → X}

open Components

def couple (hx : MeasurePreserving x σ μ) (hc : MeasurePreserving c σ κ) : Coupling μ κ where
  law := σ.map (fun t => (x t,c t))
  fst := ⟨measurable_fst,(Measure.map_map measurable_fst
    (hx.measurable.prodMk hc.measurable)).trans hx.map_eq⟩
  snd := ⟨measurable_snd,(Measure.map_map measurable_snd
    (hx.measurable.prodMk hc.measurable)).trans hc.map_eq⟩
  prob := Measure.isProbabilityMeasure_map (hx.measurable.prodMk hc.measurable).aemeasurable

theorem sample_couple (hx : MeasurePreserving x σ μ) (hc : MeasurePreserving c σ κ) :
    MeasurePreserving (fun t => (x t,c t)) σ (couple hx hc).law :=
  ⟨hx.measurable.prodMk hc.measurable,rfl⟩

theorem shared_pair (p : Around σ μ ν κ ρ x y c d)
    (h : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t))) :
    SharedPair μ κ F G K N := by
  have hu := p.yd.measurable.comap_le
  have hk : ∀ᵐ t ∂σ, ∀ᵐ s ∂conditional σ hu t, (y s,d s) = (y t,d t) :=
    known hu (Measurable.of_comap_le le_rfl)
  obtain ⟨t,hx,hc,ht,hs⟩ := ((independent_conditional p.dxy.rot).and
    ((independent_conditional p.ycd.front).and (hk.and (passes hu h)))).exists
  refine ⟨y t,d t,couple hx hc,transfer_ae (sample_couple hx hc) ?_⟩
  filter_upwards [ht,hs] with s he hh
  obtain ⟨hy,hd⟩ := Prod.mk.inj he
  rw [hy,hd] at hh
  exact hh

end Pythagorean.Cross

