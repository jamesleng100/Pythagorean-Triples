import Pythagorean.CrossAround
import Pythagorean.CrossFixed

/-!
# The operator square restricted to active intersections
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

def overlap (μ κ : Measure X) (F : X → B →L[ℂ] A) (K : X → E →L[ℂ] A) : Submodule ℂ A :=
  active μ F ⊓ active κ K

instance overlapComplete : CompleteSpace (overlap μ κ F K) :=
  ((silent μ F).isClosed_orthogonal.inter (silent κ K).isClosed_orthogonal).completeSpace_coe

theorem overlap_swap : overlap μ κ F K = overlap κ μ K F := inf_comm _ _

abbrev edge (μ κ ρ : Measure X) (F : X → B →L[ℂ] A)
    (K : X → E →L[ℂ] A) (N : X → H →L[ℂ] B) :=
  fun i => compress (overlap μ ρ (rev F) N) (overlap μ κ F K) (F i)

abbrev columnEdge (κ μ ν : Measure X) (K : X → E →L[ℂ] A)
    (F : X → B →L[ℂ] A) (G : X → H →L[ℂ] E) :=
  fun i => compress (overlap ν κ G (rev K)) (overlap μ κ F K) (K i)


variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [StandardBorelSpace X]
  {σ : Measure Ω} [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ]
  {x y c d : Ω → X}

variable [SecondCountableTopology A] [SecondCountableTopology B]
  [SecondCountableTopology E] [SecondCountableTopology H]
  (p : Around σ μ ν κ ρ x y c d)
  (h : ∀ᵐ t ∂σ, Tile (F (x t)) (G (y t)) (K (c t)) (N (d t)))

include p h

theorem reduce_row :
    ∀ᵐ i ∂μ, Reduces (overlap μ ρ (rev F) N) (overlap μ κ F K) (F i) := by
  filter_upwards [own μ F,intertwines p.xc p.xd h] with i hi hj
  exact hi.inf hj

theorem reduce_column :
    ∀ᵐ i ∂κ, Reduces (overlap ν κ G (rev K)) (overlap μ κ F K) (K i) := by
  filter_upwards [own κ K,intertwines p.transpose.xc p.transpose.xd
    (h.mono fun _ ht => ht.transpose)] with i hi hj
  exact hj.inf hi

theorem compress_tile :
    ∀ᵐ t ∂σ, Tile (edge μ κ ρ F K N (x t)) (edge ν κ ρ G (rev K) (rev N) (y t))
      (columnEdge κ μ ν K F G (c t)) (columnEdge ρ μ ν N (rev F) (rev G) (d t)) := by
  have hf := reduce_row p h
  have hg := reduce_row (K := rev K) (N := rev N) p.flip (h.mono fun _ ht => ht.flip)
  have hk := reduce_column p h
  have hn := reduce_column (F := rev F) (G := rev G) p.reverse (h.mono fun _ ht => ht.reverse)
  filter_upwards [h,p.xcd.first.quasiMeasurePreserving.ae hf,
    p.ycd.first.quasiMeasurePreserving.ae hg,p.cxy.first.quasiMeasurePreserving.ae hk,
    p.dxy.first.quasiMeasurePreserving.ae hn] with t ht ht₁ ht₂ ht₃ ht₄
  exact ht.compressed ht₁ ht₂ ht₃ ht₄

theorem row_fixed : FixedSquare μ (edge μ κ ρ F K N) :=
  compress_fixed (show overlap μ κ F K ≤ active μ F from inf_le_left)
    (show overlap μ κ F K ≤ active κ K from inf_le_right)
    (reduce_row p h) p.cxy.front h

theorem column_fixed : FixedSquare κ (columnEdge κ μ ν K F G) :=
  compress_fixed (show overlap μ κ F K ≤ active κ K from inf_le_right)
    (show overlap μ κ F K ≤ active μ F from inf_le_left)
    (reduce_column p h) p.xcd.front (h.mono fun _ ht => ht.transpose)

end Pythagorean.Cross

