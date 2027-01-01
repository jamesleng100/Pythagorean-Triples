import Pythagorean.CubePeel

/-!
# A bounded function at the distinguished slot

All possible sets left in the box after the other seven factors
are removed can be chosen before any of the functions are specified.
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Finset Filter
open scoped Classical

def pinned (i : Eight) (N : ℕ) (P : ℤ → ℂ) (χ : Eight → D →* Circle) (j : Eight) :=
  if j = i then P else clip (2*N) (χ j)

def region (L : Eight → Lattice) (N : ℕ) (i : Eight) (u : Eight → ℤ → Prop) :=
  (Gaussian.box N).filter fun z => ∀ j, j ≠ i → u j (dot (L j) z)

def restricted (L : Eight → Lattice) (N : ℕ) (i : Eight) (u : Eight → ℤ → Prop)
    (P : ℤ → ℂ) (w : Bool → ℤ → ℂ) :=
  ∑ z ∈ region L N i u, P (dot (L i) z) * ∏ b, w b (dot (axes b) z)

theorem remaining (L : Eight → Lattice) (N : ℕ) (i : Eight) (u : Eight → ℤ → Prop)
    (P : ℤ → ℂ) (w : Bool → ℤ → ℂ) (χ : Eight → D →* Circle) :
    window L N (applyMasks (univ.erase i) u (pinned i N P χ)) w = restricted L N i u P w := by
  rw [window,restricted,region,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  let f := fun j => applyMasks (univ.erase i) u (pinned i N P χ) j (dot (L j) z)
  have hi : f i = P (dot (L i) z) := by simp [f,applyMasks,pinned]
  have hj (j : Eight) (h : j ≠ i) : f j = indicator (u j) (dot (L j) z) := by
    simp [f,applyMasks,h]
  change (∏ j, f j) * _ = _
  rw [← mul_prod_erase _ f (mem_univ i),hi]
  split
  · rename_i he
    have hh : ∏ j ∈ univ.erase i, f j = 1 := by
      apply prod_eq_one
      intro j hj'
      have hn := (mem_erase.mp hj').1
      rw [hj j hn,indicator,if_pos (he j hn)]
    rw [hh,mul_one]
  rename_i he
  push Not at he
  obtain ⟨j,hne,hj'⟩ := he
  have hh : ∏ j ∈ univ.erase i, f j = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨hne,mem_univ j⟩) (by rw [hj j hne,indicator,if_neg hj'])
  rw [hh,mul_zero,zero_mul]

theorem Structure.bounded_pivot (h : Structure) {L : Eight → Lattice}
    (hL : Separate L) (ha : Oblique L) {δ : ℝ} (hd : 0 < δ) (i : Eight) :
    ∃ (d H : ℕ) (α : ℝ), 0 < H ∧ 0 < α ∧
      ∀ᶠ N : ℕ in atTop, ∃ u : Fin d → Eight → ℤ → Prop,
        (∀ r j, j ≠ i → Narrow (L j) N H (u r j)) ∧
        ∀ (P : ℤ → ℂ) (w : Bool → ℤ → ℂ) (χ : Eight → D →* Circle),
        (∀ t, ‖P t‖ ≤ 1) → (∀ j t, ‖w j t‖ ≤ 1) →
        δ * scale N ≤ ‖window L N (pinned i N P χ) w‖ →
        ∃ r, α * scale N ≤ ‖restricted L N i (u r) P w‖ := by
  obtain ⟨d,H,α,hH,hα,ht⟩ := h.remove_phases hL ha hd (univ.erase i)
  refine ⟨d,H,α,hH,hα,?_⟩
  filter_upwards [ht] with N hn
  obtain ⟨u,hu,hv⟩ := hn
  refine ⟨u,fun r j hne => hu r _ (mem_erase.mpr ⟨hne,mem_univ j⟩),?_⟩
  intro P w χ hP hw hh
  have hb (j : Eight) (t : ℤ) : ‖pinned i N P χ j t‖ ≤ 1 := by
    unfold pinned
    split
    · exact hP t
    exact clip_bound _ _ _
  have hc (j : Eight) (hj : j ∈ univ.erase i) : ∃ ψ, pinned i N P χ j = clip (2*N) ψ :=
    ⟨χ j,if_neg (mem_erase.mp hj).1⟩
  obtain ⟨r,hr⟩ := hv _ _ hb hw hc hh
  rw [remaining] at hr
  exact ⟨r,hr⟩

end Pythagorean.Cube

