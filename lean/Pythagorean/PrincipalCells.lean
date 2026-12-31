import Pythagorean.PrincipalBoolean

/-!
# Heavy prefix cells
-/

noncomputable section

namespace Pythagorean.Principal

open Set
open scoped Classical

variable {I G : Type} [CommGroup G] {i : I} {H K : Subgroup G}
    {a b : G} {x y : I → G} {μ : Mass (I → G)} {η : ℝ}

def cell (i : I) (H : Subgroup G) (a : G) := {x : I → G | Same H (x i) a}

theorem cell_equal (i : I) (h : Same H a b) : cell i H a = cell i H b := by
  ext x
  exact ⟨fun hx => Same.trans hx h,fun hx => Same.trans hx h.symm⟩

theorem cell_disjoint (h : cell i H a ≠ cell i H b) : Disjoint (cell i H a) (cell i H b) :=
  disjoint_left.mpr fun _ ha hb => h (cell_equal i ((Same.symm ha).trans hb))

theorem cell_coset (i : I) (H : Subgroup G) (a : G) : Cosetal (cell i H a) := by
  intro x hx y hy z hz
  have hh : Same H (x i) (y i) := Same.trans hx (Same.symm hy)
  change (x i / y i * z i) / a ∈ H
  rw [mul_div_assoc]
  exact H.mul_mem hh hz

theorem cell_mono (i : I) (a : G) (h : H ≤ K) : cell i H a ⊆ cell i K a :=
  fun _ hx => Same.mono hx h

def Heavy (μ : Mass (I → G)) (η : ℝ) (i : I) (H : Subgroup G) (x : I → G) :=
  η ≤ μ (cell i H (x i))

def Light (μ : Mass (I → G)) (η : ℝ) (i : I) (H : Subgroup G) (x : I → G) :=
  ¬ Heavy μ η i H x

theorem heavy_mono (h : Heavy μ η i H x) (hl : H ≤ K) : Heavy μ η i K x :=
  le_trans h (μ.mono (cell_mono _ _ hl))

theorem light_mono (h : Light μ η i K x) (hl : H ≤ K) : Light μ η i H x :=
  fun hx => h (heavy_mono hx hl)

end Pythagorean.Principal

