import Pythagorean.RotationDensity
import Pythagorean.GridAperiodic

/-!
# Inserting a fixed rectangular grid into the enclosing square
-/

noncomputable section

namespace Pythagorean.Gaussian

open Sieve Filter Finset
open scoped Classical Topology

variable (g : Grid) (f : Param → ℂ)

def insideGrid (g : Grid) (n : ℕ) (z : Lattice) :=
  ∃ x : Grid.Square n, location (g.shape x) = z

def insertGrid (g : Grid) (f : Param → ℂ) (n : ℕ) (z : Lattice) :=
  if h : insideGrid g n z then f (g.shape h.choose) else 0

theorem grid_entry {n : ℕ} (x : Grid.Square n) :
    insertGrid g f n (location (g.shape x)) = f (g.shape x) := by
  have hh : insideGrid g n (location (g.shape x)) := ⟨x,rfl⟩
  rw [insertGrid,dif_pos hh,location_inj hh.choose_spec]

def sizeAt (g : Grid) (n : ℕ) := g.size * (n+1)

def side (g : Grid) (N : ℕ) := N/g.size - 1

def envelope (g : Grid) (f : Param → ℂ) (N : ℕ) (z : Lattice) :=
  if g.size ≤ N then insertGrid g f (side g N) z else 0

theorem sizeAt_ge (n : ℕ) : g.size ≤ sizeAt g n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem side_size (n : ℕ) : side g (sizeAt g n) = n := by
  rw [side,sizeAt,Nat.mul_div_cancel_left _ (by unfold Grid.size; positivity),Nat.add_sub_cancel]

theorem size_side {N : ℕ} (h : g.size ≤ N) : sizeAt g (side g N) ≤ N := by
  have hh : 1 ≤ N/g.size := (Nat.le_div_iff_mul_le (by unfold Grid.size; positivity)).mpr
    (by simpa using h)
  rw [sizeAt,side,Nat.sub_add_cancel hh]
  exact Nat.mul_div_le _ _

theorem envelope_support (N : ℕ) : Supported N (envelope g f N) := by
  intro z hz
  by_cases hh : g.size ≤ N
  · by_cases he : insideGrid g (side g N) z
    · obtain ⟨x,rfl⟩ := he
      exact point_of_mem ((mem_triangle _ _).mpr ((g.shape_bound x).trans (size_side g hh)))
    simp [envelope,insertGrid,hh,he] at hz
  simp [envelope,hh] at hz

theorem envelope_bound (h : ∀ p, ‖f p‖ ≤ 1) (N : ℕ) (z : Lattice) :
    ‖envelope g f N z‖ ≤ 1 := by
  unfold envelope insertGrid
  split_ifs <;> first | exact h _ | simp

theorem grid_total (n : ℕ) :
    total (sizeAt g n) (envelope g f (sizeAt g n)) =
      ∑ x : Grid.Square n, f (g.shape x) := by
  let k := sizeAt g n
  have hx (x : Grid.Square n) : ∃ y : Grid.Square k, point y = location (g.shape x) :=
    point_of_mem ((mem_triangle _ _).mpr (g.shape_bound x))
  choose j hj using hx
  have hi : Function.Injective j := by
    intro x y he
    exact g.shape_injective n (location_inj
      ((hj x).symm.trans ((congrArg point he).trans (hj y))))
  simp only [total,envelope,if_pos (sizeAt_ge g n),side_size]
  let F := fun y : Grid.Square k => insertGrid g f n (point y)
  have hu : ∑ y, F y = ∑ y ∈ univ.image j, F y := by
    symm
    apply sum_subset (subset_univ _)
    intro y _ hn
    have hny : ¬ insideGrid g n (point y) := by
      rintro ⟨x,hh⟩
      exact hn (mem_image.mpr ⟨x,mem_univ _,point_inj ((hj x).trans hh)⟩)
    simp [F,insertGrid,hny]
  change ∑ y, F y = _
  rw [hu,sum_image hi.injOn]
  exact sum_congr rfl fun x _ => by rw [show F (j x) = _ from congrArg (insertGrid g f n)
    (hj x),grid_entry]

theorem grid_cancel
    (h : Tendsto (fun N => total N (envelope g f N) / (scale N:ℂ)) atTop (𝓝 0)) :
    Tendsto (fun n => cmean fun x : Grid.Square n => f (g.shape x)) atTop (𝓝 0) := by
  have ht : Tendsto (sizeAt g) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (by unfold Grid.size; positivity))
  have h₁ := ((h.comp ht).norm.const_mul ((g.size+1:ℝ)^2))
  rw [norm_zero,mul_zero] at h₁
  refine squeeze_zero_norm (fun n => ?_) h₁
  simp only [Function.comp_apply,grid_total,cmean,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (scale_pos _),Complex.norm_natCast,scale_card]
  have ha : scale (sizeAt g n) ≤ (g.size+1:ℝ)^2 * scale n := by
    simp only [scale,sizeAt,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← mul_div_assoc,div_le_div_iff₀ (scale_pos _) (scale_pos _)]
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans_eq (by ring)

end Pythagorean.Gaussian

