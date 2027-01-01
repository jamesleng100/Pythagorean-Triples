import Pythagorean.CubeErasure
import Pythagorean.CubeCell

/-!
# Two auxiliary coordinate factors and one strip replacement
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Finset
open scoped Classical

def Oblique (L : Eight → Lattice) := ∀ i, ¬ axial (L i)

theorem oblique_turn {p : ℕ} (t : Turn p) (i : Slot) : ¬ axial (t.coeff i) := by
  intro ha
  obtain ⟨k,hk⟩ : ∃ k : ℤ, normSq (t.coeff i) = k^2 := by
    rcases ha with h|h
    · exact ⟨(t.coeff i).2,by simp [normSq,h,sq]⟩
    exact ⟨(t.coeff i).1,by simp [normSq,h,sq]⟩
  rw [t.length] at hk
  have hd : p * factor i = k.natAbs^2 := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] using congrArg Int.natAbs hk
  have hp : p ∣ k.natAbs := t.prime.dvd_of_dvd_pow (hd ▸ dvd_mul_right p (factor i))
  have h₂ := pow_dvd_pow_of_dvd hp 2
  rw [← hd,sq] at h₂
  exact Turn.cannot_divide i t.large (Nat.dvd_of_mul_dvd_mul_left t.prime.pos h₂)

theorem oblique_forms {p q : ℕ} (t : Turn p) (u : Turn q) : Oblique (forms t u) := by
  intro i
  simp only [forms]
  split <;> exact oblique_turn _ _

def axes (b : Bool) : Lattice := if b then (0,1) else (1,0)

def window (L : Eight → Lattice) (N : ℕ) (f : Eight → ℤ → ℂ) (w : Bool → ℤ → ℂ) :=
  ∑ z ∈ Gaussian.box N, (∏ i, f i (dot (L i) z)) * ∏ b, w b (dot (axes b) z)

def indicator (u : ℤ → Prop) (t : ℤ) : ℂ := if u t then 1 else 0

theorem indicator_bound (u : ℤ → Prop) (t : ℤ) : ‖indicator u t‖ ≤ 1 := by
  unfold indicator
  split <;> simp

variable {L : Eight → Lattice} {i : Eight} {N Q b : ℕ}

theorem transverse_axes (h : Oblique L) (i : Eight) (j : Bool) : det (L i) (axes j) ≠ 0 := by
  have ha : (L i).1 ≠ 0 := fun he => h i (Or.inl he)
  have hb : (L i).2 ≠ 0 := fun he => h i (Or.inr he)
  cases j <;> simp [det,axes,ha,hb]

theorem transverse_window (h : Oblique L) (hL : Separate L) (i : Eight)
    (j : Eight ⊕ Bool) (hj : j ∈ other i) : det (L i) (Sum.elim L axes j) ≠ 0 := by
  cases j with
  | inl j => exact hL i j (Ne.symm (mem_erase.mp (inl_mem_disjSum.mp hj)).1)
  | inr j => exact transverse_axes h i j

theorem window_eq (L : Eight → Lattice) (N : ℕ) (f g : Eight → ℤ → ℂ) (w : Bool → ℤ → ℂ)
    (he : ∀ j, j ≠ i → f j = g j) :
    window L N f w = ∑ z ∈ Gaussian.box N, f i (dot (L i) z) *
      ∏ j ∈ other i, Sum.elim g w j (dot (Sum.elim L axes j) z) := by
  refine sum_congr rfl fun z _ => ?_
  rw [other,prod_disjSum,← mul_assoc]
  have hh : (∏ j ∈ univ.erase i, g j (dot (L j) z)) =
      ∏ j ∈ univ.erase i, f j (dot (L j) z) := by
    refine prod_congr rfl fun j hj => ?_
    rw [he j (mem_erase.mp hj).1]
  simp only [Sum.elim_inl,Sum.elim_inr,hh,
    mul_prod_erase _ (fun j => f j (dot (L j) z)) (mem_univ i)]

theorem window_corr (L : Eight → Lattice) (N : ℕ) (f : Eight → ℤ → ℂ) (w : Bool → ℤ → ℂ)
    {χ : D →* Circle} (he : f i = clip (2*N) χ) :
    window L N f w = corr (L i) (other i) (Sum.elim L axes) N χ (Sum.elim f w) := by
  rw [window_eq (i := i) L N f f w (fun _ _ => rfl),he,corr]

theorem window_restrict (L : Eight → Lattice) (N : ℕ) (f : Eight → ℤ → ℂ)
    (w : Bool → ℤ → ℂ) (i : Eight) (r : Cells Q b) :
    window L N (Function.update f i (indicator (strip (L i) N r))) w =
      ∑ z ∈ (Gaussian.box N).filter (fun z => strip (L i) N r (dot (L i) z)),
        ∏ j ∈ other i, Sum.elim f w j (dot (Sum.elim L axes j) z) := by
  rw [window_eq (i := i) _ _ _ f w (fun _ h => Function.update_of_ne h _ _),
    Function.update_self,sum_filter]
  exact sum_congr rfl fun z _ => by simp only [indicator,ite_mul,one_mul,zero_mul]

end Pythagorean.Cube

