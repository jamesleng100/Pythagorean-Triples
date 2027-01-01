import Pythagorean.CodePreserve

/-!
# Completing one row by crossing the columns

Products of phases along the columns are constants. Removing
the product of the initial row leaves a constant product of the
other two rows. Their independence forces each to be constant.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

open Catalogue Lines

def rowProduct {X : Type} [MetricSpace X] [CompactSpace X] (t : Tuple) (z : Three X) : Circle :=
  productAt Components.Order.natural (decode t.1) (decode t.2.1) (decode t.2.2) z

theorem Ready.flat {t : Tuple} {z : Three A.X} (h : Ready A P z t) :
    Flat (fibre A P z) (rowProduct t) := h.matched.2.2.2

theorem ordered_product (a : Components.Order) (f : Position → Circle) :
    f a.i * f a.j * f a.k = f .first * f .second * f .third := by
  obtain ⟨i,j,k,ij,ik,jk⟩ := a
  cases i <;> cases j <;> cases k <;> try contradiction
  all_goals dsimp only <;> ac_rfl

theorem product_grid {X : Type} [MetricSpace X] [CompactSpace X] (a : Components.Order)
    (w : Three Tuple) (v : Three (Three X)) :
    rowProduct (row a.i w) (row a.i v) * rowProduct (row a.j w) (row a.j v) *
      rowProduct (row a.k w) (row a.k v) =
    rowProduct (left w) (left v) * rowProduct (mid w) (mid v) * rowProduct (right w) (right v) := by
  rw [ordered_product a (fun i => rowProduct (row i w) (row i v))]
  simp only [rowProduct,productAt,Components.Order.natural,Position.view,row,tripleMap,left,mid,right]
  ac_rfl

variable {v : Three (Three A.X)} {σ : Measure (Three (Three A.X))}
  [IsProbabilityMeasure σ] {w : Three Tuple}

theorem row_flat (s : SquareLaws A P σ v) (a : Components.Order)
    (hc : ∀ k : Position, Ready A P (k.view v) (k.view w))
    (hi : Ready A P (row a.i v) (row a.i w)) :
    Flat (fibre A P (row a.j v)) (rowProduct (row a.j w)) := by
  obtain ⟨z,hz⟩ := Ready.flat hi
  have he (k : Position) := Ready.flat (hc k)
  choose b hb using he
  have hu (k : Position) := (s.cols.marginal k).quasiMeasurePreserving.ae (hb k)
  let B := b .first * b .second * b .third
  have ht : ∀ᵐ p ∂(fibre A P (row a.k v)).prod (fibre A P (row a.j v)),
      z * rowProduct (row a.j w) p.2 * rowProduct (row a.k w) p.1 = B := by
    refine transfer_ae (s.rows a.k a.j a.jk.symm) ?_
    filter_upwards [(s.row_mp a.i).quasiMeasurePreserving.ae hz,hu .first,hu .second,hu .third]
      with t ht h₁ h₂ h₃
    change z * rowProduct (row a.j w) (row a.j t) * rowProduct (row a.k w) (row a.k t) = B
    rw [← ht,product_grid]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) h₁ h₂) h₃
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod ht).exists
  obtain ⟨y,hy⟩ := hx.exists
  refine ⟨rowProduct (row a.j w) y,?_⟩
  filter_upwards [hx] with t h
  exact mul_left_cancel (mul_right_cancel (h.trans hy.symm))

theorem complete_row (s : SquareLaws A P σ v) {i : Position}
    (hc : ∀ k : Position, Ready A P (k.view v) (k.view w))
    (hi : Ready A P (row i v) (row i w)) (j : Position) :
    Ready A P (row j v) (row j w) := by
  by_cases he : i = j
  · exact he ▸ hi
  obtain ⟨k,hk,hl⟩ : ∃ k : Position, i ≠ k ∧ j ≠ k := by
    cases i <;> cases j <;> first
      | contradiction
      | refine ⟨.first,?_⟩ <;> decide
      | refine ⟨.second,?_⟩ <;> decide
      | refine ⟨.third,?_⟩ <;> decide
  have hv (l : Position) : Valid (states A (row j v) l) (l.view (row j w)) := by
    unfold states
    rw [cell,cell]
    exact ((hc l).at_view j).1
  exact ⟨hv .first,hv .second,hv .third,decode_single _,decode_single _,decode_single _,
    row_flat s ⟨i,j,k,he,hk,hl⟩ hc hi⟩

end Pythagorean.Codes

