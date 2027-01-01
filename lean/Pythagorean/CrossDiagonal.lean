import Pythagorean.CrossOverlap
import Pythagorean.CrossCommuting
import Pythagorean.CrossShared

/-!
# Commuting relative products on the active intersections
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

def Products (μ κ : Measure X) (F : X → B →L[ℂ] A) (K : X → E →L[ℂ] A) : Prop :=
  ∀ᵐ x ∂μ, ∀ᵐ x' ∂μ, ∀ᵐ c ∂κ, ∀ᵐ c' ∂κ,
    Commute (rel (F x) (F x')) (rel (K c) (K c'))

structure FourProducts (μ κ : Measure X) (F : X → B →L[ℂ] A) (K : X → E →L[ℂ] A) : Prop where
  rows : Products μ μ F F
  across : Products μ κ F K
  back : Products κ μ K F
  columns : Products κ κ K K


variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [StandardBorelSpace X]
  {σ : Measure Ω} [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
  {x y c d : Ω → X}

theorem products (hp : Around σ μ ν κ ρ x y c d)
    (ht : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t)))
    (hi : IndependentPairs μ ν κ ρ F G K N)
    (hf : FixedSquare μ F) (hf' : FixedSquare μ (rev F))
    (hk : FixedSquare κ K) (hk' : FixedSquare κ (rev K)) :
    FourProducts μ κ F K := by
  obtain ⟨P,hP,h₁⟩ := hf
  obtain ⟨Q,hQ,_⟩ := hf'
  obtain ⟨R,hR,h₂⟩ := hk
  obtain ⟨S,hS,_⟩ := hk'
  have h := shared_pair hp ht
  exact ⟨same_direction hi h h₂ hP hQ hR,hi.mixed,hi.transpose.mixed,
    same_direction hi.transpose h.transpose h₁ hR hS hP⟩

variable [SecondCountableTopology A] [SecondCountableTopology B]
  [SecondCountableTopology E] [SecondCountableTopology H]
  (p : Around σ μ ν κ ρ x y c d)
  (h : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t)))

include p h

theorem fixed_reverse_row : FixedSquare μ (rev (edge μ κ ρ F K N)) := by
  have he : rev (edge μ κ ρ F K N) =
      fun i => compress (overlap μ κ F K) (overlap μ ρ (rev F) N) ((F i)†) :=
    funext fun i => compress_adjoint (F i)
  rw [he]
  exact compress_fixed (F := rev F) (G := rev G)
    (show overlap μ ρ (rev F) N ≤ active μ (rev F) from inf_le_left)
    (show overlap μ ρ (rev F) N ≤ active ρ N from inf_le_right)
    ((reduce_row p h).mono fun _ ht => ht.adjoint) p.dxy.front (h.mono fun _ ht => ht.reverse)

theorem fixed_reverse_column : FixedSquare κ (rev (columnEdge κ μ ν K F G)) := by
  have he : rev (columnEdge κ μ ν K F G) =
      fun i => compress (overlap μ κ F K) (overlap ν κ G (rev K)) ((K i)†) :=
    funext fun i => compress_adjoint (K i)
  rw [he]
  exact compress_fixed (F := rev K) (G := rev N)
    (show overlap ν κ G (rev K) ≤ active κ (rev K) from inf_le_right)
    (show overlap ν κ G (rev K) ≤ active ν G from inf_le_left)
    ((reduce_column p h).mono fun _ ht => ht.adjoint) p.ycd.front
    (h.mono fun _ ht => ht.transpose.reverse)

theorem square_products
    (hi : IndependentPairs μ ν κ ρ (edge μ κ ρ F K N) (edge ν κ ρ G (rev K) (rev N))
      (columnEdge κ μ ν K F G) (columnEdge ρ μ ν N (rev F) (rev G))) :
    FourProducts μ κ (edge μ κ ρ F K N) (columnEdge κ μ ν K F G) :=
  products p (compress_tile p h) hi (row_fixed p h) (fixed_reverse_row p h)
    (column_fixed p h) (fixed_reverse_column p h)

end Pythagorean.Cross

