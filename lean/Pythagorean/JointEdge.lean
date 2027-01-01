import Pythagorean.JointClip
import Pythagorean.JointBounds

/-!
# Applying the cyclic estimate inside one congruence class
-/

noncomputable section

namespace Pythagorean.Joint

open Gaussian Cube Sieve Filter Finset
open scoped Classical Topology

variable {Q : ℕ} {L : Eight → Lattice} {i : Eight} {χ : D →* Circle}

def walls (a : Lattice) (r : ZMod Q) (b : Bool) (v : ℤ) :=
  if b then indicator (fun x => ((a.2*x:ℤ):ZMod Q) = 1-r) v
  else indicator (fun x => ((a.1*x:ℤ):ZMod Q) = r) v

theorem walls_bound (a : Lattice) (r : ZMod Q) (b : Bool) (v : ℤ) : ‖walls a r b v‖ ≤ 1 := by
  unfold walls
  split <;> exact indicator_bound _ _

theorem walls_sum [NeZero Q] (a : Lattice) (z : Lattice) :
    (∑ r : ZMod Q, ∏ b, walls a r b (dot (axes b) z)) =
    if (dot a z:ZMod Q) = 1 then 1 else 0 := by
  let x : ZMod Q := (a.1*z.1:ℤ)
  let y : ZMod Q := (a.2*z.2:ℤ)
  have he : (dot a z:ZMod Q) = x+y := Int.cast_add _ _
  rw [he,sum_eq_single x]
  · have hh : y = 1-x ↔ x+y = 1 := eq_sub_iff_add_eq'
    simp only [Fintype.prod_bool,walls,axes,Bool.false_eq_true,if_true,if_false,dot,
      one_mul,zero_mul,add_zero,zero_add,indicator]
    change (if y = 1-x then (1:ℂ) else 0) * (if x = x then 1 else 0) = _
    simp only [hh,if_pos rfl,mul_one]
  · intro r _ hr
    simp only [Fintype.prod_bool,walls,axes,Bool.false_eq_true,if_true,if_false,dot,
      one_mul,zero_mul,add_zero,zero_add,indicator,
      if_neg (show ((a.1*z.1:ℤ):ZMod Q) ≠ r from hr.symm),mul_zero]
  simp

def edge (Q : ℕ) (L : Eight → Lattice) (i : Eight) (N n : ℕ)
    (χ : D →* Circle) (f : Eight → ℤ → ℂ) :=
  ∑ z ∈ Gaussian.box N, (if (dot (L i) z:ZMod Q) = 1 then clip n χ (dot (L i) z) else 0) *
    ∏ j ∈ univ.erase i, f j (dot (L j) z)

theorem edge_sum (Q : ℕ) [NeZero Q] (L : Eight → Lattice) (i : Eight) (N n : ℕ)
    (χ : D →* Circle) (f : Eight → ℤ → ℂ) :
    edge Q L i N n χ f =
      ∑ r : ZMod Q, clipped (L i) (other i) (Sum.elim L axes) N n χ
        (Sum.elim f (walls (L i) r)) := by
  unfold edge clipped
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun z _ => ?_
  simp only [other,prod_disjSum,Sum.elim_inl,Sum.elim_inr,← mul_sum,walls_sum]
  split <;> simp

theorem edge_cancel (hs : Structure) (hL : Separate L) (ho : Oblique L) (hχ : ¬ Pretends χ)
    (Q : ℕ) [NeZero Q] (J : ℕ → ℕ) {B : ℕ}
    (hl : ∀ᶠ N : ℕ in atTop, J N ≤ 2*N ∧ N+1 ≤ B*J N)
    (f : ℕ → Eight → ℤ → ℂ) (hf : ∀ N j s, ‖f N j s‖ ≤ 1) (i : Eight) :
    Tendsto (fun N => edge Q L i N (J N) χ (f N) / (scale N:ℂ)) atTop (𝓝 0) := by
  have ht (r : ZMod Q) := hs.variable_clip (ho i) (transverse_window ho hL i) χ hχ J hl
    (fun N => Sum.elim (f N) (walls (L i) r))
    (by rintro N (j|b) _ s; exact hf _ _ _; exact walls_bound _ _ _ _)
  simpa only [edge_sum,sum_div,sum_const_zero] using
    tendsto_finsetSum univ (fun r : ZMod Q => fun _ => ht r)

end Pythagorean.Joint

