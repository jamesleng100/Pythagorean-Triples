import Pythagorean.CrossLift
import Pythagorean.CrossActive
import Pythagorean.CrossRestrict

/-!
# The other-direction projections intertwine and commute

Only two-coordinate marginals are needed here. These facts hold
before restriction to the intersections.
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

abbrev rev (F : X → B →L[ℂ] A) := fun x => ((F x)†)

@[simp] theorem rev_rev (F : X → B →L[ℂ] A) : rev (rev F) = F := by
  funext x
  exact adjoint_adjoint _

variable [SecondCountableTopology A] [SecondCountableTopology B]

theorem own (μ : Measure X) (F : X → B →L[ℂ] A) :
    ∀ᵐ x ∂μ, Reduces (active μ (rev F)) (active μ F) (F x) := by
  filter_upwards [range_active μ F,range_active μ (rev F)] with x hx hx'
  exact ⟨fun _ _ => hx _,fun _ _ => hx' _⟩


variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [StandardBorelSpace X]
  {σ : Measure Ω} [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
  {x y c d : Ω → X}

theorem maps_across (hd : MeasurePreserving (fun t => (x t,d t)) σ (μ.prod ρ))
    (hc : MeasurePreserving c σ κ)
    (h : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t))) :
    ∀ᵐ i ∂μ, ∀ u ∈ active ρ N, F i u ∈ active κ K := by
  have he : ∀ᵐ p ∂μ.prod ρ, ∀ v, F p.1 (N p.2 v) ∈ active κ K := by
    refine transfer_ae hd ?_
    filter_upwards [h,hc.quasiMeasurePreserving.ae (range_active κ K)] with t ht hk v
    change F (x t) (N (d t) v) ∈ active κ K
    rw [ht.main]
    exact hk _
  exact (Measure.ae_ae_of_ae_prod he).mono fun _ hx => map_active hx

theorem intertwines (hc : MeasurePreserving (fun t => (x t,c t)) σ (μ.prod κ))
    (hd : MeasurePreserving (fun t => (x t,d t)) σ (μ.prod ρ))
    (h : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t))) :
    ∀ᵐ i ∂μ, Reduces (active ρ N) (active κ K) (F i) := by
  have hf := maps_across hd (measurePreserving_snd.comp hc) h
  have hr : ∀ᵐ i ∂μ, ∀ u ∈ active κ K, ((F i)†) u ∈ active ρ N :=
    maps_across (F := rev F) (G := rev G) hc (measurePreserving_snd.comp hd)
      (h.mono fun _ ht => ht.reverse)
  filter_upwards [hf,hr] with i hi hi'
  exact ⟨hi,hi'⟩

theorem active_commute (h : ∀ᵐ i ∂μ, Reduces (active ρ N) (active κ K) (F i)) :
    Commute (active μ F).starProjection (active κ K).starProjection := by
  let U := active μ F
  let P := (active κ K).starProjection
  have hm : ∀ v ∈ U, P v ∈ U := by
    refine map_active ?_
    filter_upwards [h,range_active μ F] with i hi hi' v
    exact (hi.intertwine v).symm ▸ hi' _
  have hp : (P†) = P :=
    ((ContinuousLinearMap.eq_adjoint_iff P P).mpr
      (active κ K).inner_starProjection_left_eq_right).symm
  have hh : Reduces U U P := ⟨hm,by rw [hp]; exact hm⟩
  exact ContinuousLinearMap.ext hh.intertwine

end Pythagorean.Cross

