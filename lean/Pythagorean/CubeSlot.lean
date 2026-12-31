import Pythagorean.CubeIntegral
import Pythagorean.PrincipalCuts
import Pythagorean.PrincipalTensor

/-!
# A designated slot of the eight linear forms
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Sieve Principal Finset Filter Concentration PrimeScale
open scoped Classical

variable {L : Eight → Lattice} {δ : ℝ}

theorem Separate_nonzero (h : Separate L) (i : Eight) : L i ≠ 0 := by
  have hj : i ≠ (i.1,!i.2) := by
    intro he
    have hh := congrArg Prod.snd he
    cases hi : i.2 <;> simp [hi] at hh
  intro hz
  exact h i _ hj (by simp [det,hz])

theorem sample_corr (L : Eight → Lattice) (N : ℕ) (i : Eight)
    (χ : (Eight → D) →* Circle) :
    (∑ z ∈ sample L N, (χ (inputs L z) : ℂ)) =
      corr (L i) (univ.erase i) L N (component χ i)
        (fun j => clip (2*N) (component χ j)) := by
  rw [sample,sum_filter,corr]
  refine sum_congr rfl fun z _ => ?_
  let g := fun j => clip (2*N) (component χ j) (dot (L j) z)
  change _ = g i * ∏ j ∈ univ.erase i, g j
  rw [mul_prod_erase _ g (mem_univ i)]
  split
  · rename_i hin
    rw [tensor]
    refine prod_congr rfl fun j _ => ?_
    simp only [g,clip,Nat.cast_mul,Nat.cast_ofNat,if_pos (hin j),inputs]
  rename_i hout
  obtain ⟨j,hj⟩ := not_forall.mp hout
  exact (prod_eq_zero (mem_univ j)
    (by simp only [g,clip,Nat.cast_mul,Nat.cast_ofNat,if_neg hj] : g j = 0)).symm

theorem Structure.slot_detect (h : Structure) (hL : Separate L) (hd : 0 < δ) (i : Eight) :
    ∃ (d : ℕ) (α : ℝ), 0 < α ∧ ∀ᶠ N : ℕ in atTop,
      ∃ t : Fin d → Finset ℕ, (∀ r, t r ⊆ interval (↑(2*N:ℕ))) ∧ Principal.Detects L N i t δ α := by
  obtain ⟨u⟩ := factor_axis (Separate_nonzero hL i)
  have ht (j : Eight) (hj : j ∈ univ.erase i) : det (L i) (L j) ≠ 0 :=
    hL _ _ (Ne.symm (mem_erase.mp hj).1)
  obtain ⟨Q,b,α,_,_,ha,hh⟩ := h.integral_detect u (univ.erase i) L ht hd
  let e := Fintype.equivFin (Cells Q b)
  refine ⟨Fintype.card (Cells Q b),α,ha,?_⟩
  filter_upwards [hh] with N hN
  refine ⟨fun r => chunk (u.extent N) Q b (e.symm r),?_,?_⟩
  · intro r n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
    rw [interval,Nat.floor_natCast]
    exact mem_Icc.mpr ⟨hn₁,hn₂.trans (u.extent_bounds N).2⟩
  intro χ hχ
  rw [sample_corr L N i] at hχ
  obtain ⟨r,hr⟩ := hN (component χ i) (fun j => clip (2*N) (component χ j))
    (fun _ _ _ => clip_bound _ _ _) hχ
  refine ⟨e r,?_⟩
  simp only [e.symm_apply_apply]
  exact hr

end Pythagorean.Cube

