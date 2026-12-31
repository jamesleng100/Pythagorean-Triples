import Pythagorean.Grid
import Pythagorean.Empirical

/-!
# Transfer to mixtures of rectangular grids

Coincidences across different grids are harmless. An individual
grid is injective in its two free parameters.
-/

noncomputable section

namespace Pythagorean.Grid

open Finset Filter
open scoped Classical Topology

variable {I : Type} [Fintype I] [Nonempty I] (g : I → Grid)

def mixture (N : ℕ) : Weights :=
  Weights.empirical fun y : I × Square N => (g y.1).shape y.2

theorem single_mass {J : Type} [Fintype J] (f : J → Param) (hf : Function.Injective f)
    (p : Param) (a : ℝ) (ha : 0 ≤ a) :
    (∑ j, if f j = p then a else 0) ≤ a := by
  by_cases hp : ∃ j, f j = p
  · obtain ⟨j,rfl⟩ := hp
    simp [hf.eq_iff]
  push Not at hp
  simpa [hp] using ha

theorem mixture_mass (N : ℕ) (p : Param) :
    ((mixture g N).mass p).toReal ≤ 1 / ((N:ℝ)+1)^2 := by
  let a := (Fintype.card (I × Square N):ℝ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  rw [mixture,Weights.sample_real,Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    single_mass _ ((g i).shape_injective N) p a ha)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hi : (Fintype.card I:ℝ) ≠ 0 := by positivity
  simp only [a,Square,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply le_of_eq
  field_simp

theorem grid_bound : GridBound (mixture g) atTop := by
  let C := univ.sup (fun i => (g i).size) + 1
  have hc : 0 < C := Nat.succ_pos _
  have hh (i) : (g i).size ≤ C :=
    (Finset.le_sup (f := fun i => (g i).size) (mem_univ i)).trans (Nat.le_succ _)
  refine ⟨fun N => C * (N+1),(C:ℝ)^2,?_,sq_nonneg _,?_⟩
  · apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with N hn
    exact hn.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hc))
  filter_upwards with N
  constructor
  · intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact ((g x.1).shape_bound x.2).trans (Nat.mul_le_mul_right _ (hh _))
  · intro p _
    refine (mixture_mass g N p).trans ?_
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow]
    have h : (C:ℝ)^2 ≠ 0 := by positivity
    apply le_of_eq
    field_simp
    push_cast
    rfl

theorem respects : RespectsTriangles (mixture g) atTop := (grid_bound g).respects

end Pythagorean.Grid
