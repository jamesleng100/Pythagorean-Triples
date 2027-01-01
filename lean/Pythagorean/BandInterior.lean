import Pythagorean.BandContrast
import Pythagorean.BandTransition
import Pythagorean.LocalBad

/-!
# Removing thin strips and bounding both weights of a rotation
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Residues Finset
open scoped Classical

def Interior (L : Eight → Lattice) (τ : ℝ) (N : ℕ) (z : Lattice) :=
  ∀ j, τ*(N:ℝ) ≤ dot (L j) z

variable {N p q : ℕ} {L : Eight → Lattice} {τ : ℝ} {z : Lattice}

theorem boundary_count (hL : Separate L) (N : ℕ) (hτ : 0 < τ) :
    hits (sample L N) (fun z => ¬ Interior L τ N z) ≤ 32*τ * scale N := by
  let E := Icc 1 ⌊τ*(N:ℝ)⌋₊
  have he : (E.card:ℝ) ≤ τ * (2*N) := by
    unfold E
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact (Nat.floor_le (by positivity : 0 ≤ τ*(N:ℝ))).trans (by
      nlinarith [mul_nonneg hτ.le (Nat.cast_nonneg (α := ℝ) N)])
  have hh := bad_bound hL hτ.le he
  rw [size_eight,← hits_eq] at hh
  refine (hits_mono (Subset.refl _) ?_).trans (hh.trans (by push_cast; exact le_of_eq (by ring)))
  intro z hz hout
  obtain ⟨i,hi⟩ := not_forall.mp hout
  obtain ⟨hp,_,hc⟩ := line_nat hz i
  refine ⟨i,mem_Icc.mpr ⟨hp,Nat.le_floor ?_⟩⟩
  rw [← Int.cast_natCast,hc]
  exact (not_le.mp hi).le

def margin (τ : ℝ) := (τ^2 / 2)^2

theorem margin_pos (hτ : 0 < τ) : 0 < margin τ := by unfold margin; positivity

theorem safe_real {x y n : ℝ} (hn : 0 < n) (hτ : 0 < τ)
    (hy : τ*n ≤ y) (hx : y ≤ x) (hm : τ*n ≤ x-y) (hu : x ≤ n) :
    margin τ ≤ (2*x*y/(x^2+y^2))^2 ∧ margin τ ≤ 1-(2*x*y/(x^2+y^2))^2 := by
  have hy' := (mul_pos hτ hn).trans_le hy
  have hx' := hy'.trans_le hx
  have h : x^2+y^2 ≤ 2*n^2 := by
    nlinarith only [pow_le_pow_left₀ hx'.le hu 2,pow_le_pow_left₀ hy'.le (hx.trans hu) 2]
  have h₁ : (τ*n)^2 ≤ 2*x*y := by
    rw [sq]
    exact mul_le_mul ((hy.trans hx).trans (by linarith)) hy (by positivity) (by positivity)
  have h₂ : (τ*n)^2 ≤ (x-y)*(x+y) := by
    rw [sq]
    exact mul_le_mul hm (by linarith) (by positivity) (by linarith)
  have hh (a : ℝ) (ha : (τ*n)^2 ≤ a) : margin τ ≤ (a/(x^2+y^2))^2 := by
    apply pow_le_pow_left₀ (by positivity : 0 ≤ τ^2/2)
    rw [le_div_iff₀ (by positivity)]
    linarith only [ha,mul_le_mul_of_nonneg_left h (sq_nonneg τ)]
  refine ⟨hh _ h₁,(hh _ h₂).trans_eq ?_⟩
  have hs : x^2+y^2 ≠ 0 := by positivity
  field_simp
  ring

theorem safe_slope (t : Turn p) (hn : 0 < N) (hτ : 0 < τ) (ht : t.sector N z)
    (hy : τ*(N:ℝ) ≤ t.line .y z) (hm : τ*(N:ℝ) ≤ t.line .minus z) :
    margin τ ≤ t.slope z ∧ margin τ ≤ 1 - t.slope z := by
  unfold Turn.line at hy hm
  rw [Int.cast_sub] at hm
  have hx : ((t.apply z).2:ℝ) ≤ (t.apply z).1 := by exact_mod_cast ht.2.1.le
  have hu : ((t.apply z).1:ℝ) ≤ N := by exact_mod_cast ht.2.2
  simp only [Turn.slope,normSq,Int.cast_add,Int.cast_pow]
  exact safe_real (by positivity) hτ hy hx hm hu

theorem safe_pair (t : Turn p) (u : Turn q) (hn : 0 < N) (hτ : 0 < τ)
    (ht : t.sector N z) (hu : u.sector N z) (hi : Interior (forms t u) τ N z) :
    Safe (margin τ) (t.slope z) (u.slope z) := by
  have h₁ := safe_slope t hn hτ ht
    (by rw [t.linear]; exact hi ((false,false),true))
    (by rw [t.linear]; exact hi ((false,true),false))
  have h₂ := safe_slope u hn hτ hu
    (by rw [u.linear]; exact hi ((true,false),true))
    (by rw [u.linear]; exact hi ((true,true),false))
  exact ⟨h₁.1,h₁.2,h₂⟩

end Pythagorean.Bands

