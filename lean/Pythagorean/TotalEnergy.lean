import Pythagorean.BoxEnergy

/-!
# The second moment after dilation by a family of split primes
-/

noncomputable section

namespace Pythagorean.Gaussian

open Concentration Filter Finset
open scoped Topology

variable {s : Finset ℕ} (T : Family s) {F : ℕ → Lattice → ℂ}

def rotated (T : Family s) (f : Lattice → ℂ) (z : Lattice) := ∑ i : s, f ((T i).apply z)

theorem energy_split (F : ℕ → Lattice → ℂ) (N : ℕ) :
    (∑ z ∈ box N, ‖rotated T (F N) z‖^2) / scale N =
      (∑ i : s, mixed N (F N) (T i) (T i) / scale N) + off T F N := by
  rw [show (∑ z ∈ box N, ‖rotated T (F N) z‖^2) =
      ∑ i : s, ∑ j : s, mixed N (F N) (T i) (T j) from
    sum_energy _ (fun i z => F N ((T i).apply z)),sum_div,off,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  let a := fun j : s => mixed N (F N) (T i) (T j) / scale N
  have h (j : s) : a j = (if i = j then a j else 0) + (if i = j then 0 else a j) := by
    split <;> simp
  exact (sum_congr rfl (fun j (_ : j ∈ univ) => h j)).trans (by
    rw [sum_add_distrib,sum_ite_eq]; simp [a])

theorem rotated_energy (hs : ∀ N, Supported N (F N)) (hb : ∀ N z, ‖F N z‖ ≤ 1)
    (hd : Decorrelation F) :
    ∀ᶠ N : ℕ in atTop, (∑ z ∈ box N, ‖rotated T (F N) z‖^2) / scale N ≤ 2*mass s + 1 := by
  have hh (i : ↥s) : 0 < 1/(i.val:ℝ) := by have := (T i).prime.pos; positivity
  filter_upwards [eventually_all.mpr (fun i : s => bound_error i.val (hh i)),
    (off_diagonal T hd).eventually (gt_mem_nhds zero_lt_one)] with N hn he
  rw [energy_split]
  refine add_le_add ?_ he.le
  rw [mass,mul_sum]
  refine sum_le_sum fun i _ => (diagonal _ (hs N) (hb N)).trans ?_
  have hx := (abs_le.mp (((T i).single (hn i).1).trans (hn i).2)).2
  linarith

theorem cauchy_norm {I : Type} (a : Finset I) (f : I → ℂ) :
    ‖∑ i ∈ a, f i‖^2 ≤ (a.card:ℝ) * ∑ i ∈ a, ‖f i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le a f) 2).trans ?_
  simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul a
    (r := fun i => ‖f i‖) (f := fun _ => (1:ℝ)) (g := fun i => ‖f i‖^2)
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun i _ => by simp)

theorem rotated_bound (hs : ∀ N, Supported N (F N)) (hb : ∀ N z, ‖F N z‖ ≤ 1)
    (hd : Decorrelation F) :
    ∀ᶠ N : ℕ in atTop, ‖∑ z ∈ box N, rotated T (F N) z‖^2 ≤
      4 * (scale N)^2 * (2*mass s+1) := by
  filter_upwards [rotated_energy T hs hb hd] with N h
  have hh := (div_le_iff₀ (scale_pos N)).mp h
  have hc : ((box N).card:ℝ) ≤ 4 * scale N := by
    rw [box_card,scale]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  refine (cauchy_norm _ _).trans ((mul_le_mul hc hh
    (sum_nonneg fun _ _ => sq_nonneg _) (by have := scale_pos N; positivity)).trans_eq ?_)
  ring

end Pythagorean.Gaussian

