import Pythagorean.Action

/-!
# Finite sets in the positive rationals with small expansion

Boxes in a finite list of commuting generators have at most
polynomial growth, even if the generators have relations.
-/

noncomputable section

namespace Pythagorean.Spectrum

open Finset Filter
open scoped Topology Classical

variable {I : Type} [Fintype I] (a : I → D)

def word {n : ℕ} (e : I → Fin n) := ∏ i, a i ^ (e i).val

def box (n : ℕ) : Finset D :=
  univ.image (fun e : I → Fin n => word a e)

theorem box_pos {n : ℕ} (hn : 0 < n) : 0 < (box a n).card := by
  apply card_pos.mpr
  exact ⟨_,mem_image.mpr ⟨fun _ : I => (⟨0,hn⟩ : Fin n),mem_univ _,rfl⟩⟩

theorem box_size (n : ℕ) : (box a n).card ≤ n ^ Fintype.card I := by
  unfold box
  refine card_image_le.trans ?_
  simp [Fintype.card_fun]

theorem box_mono (n) : box a n ⊆ box a (n+1) := by
  intro x hx
  obtain ⟨e,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨fun i => (e i).castSucc,mem_univ _,rfl⟩

theorem box_step (n) (i : I) (x) (hx : x ∈ box a n) : a i * x ∈ box a (n+1) := by
  classical
  obtain ⟨e,_,rfl⟩ := mem_image.mp hx
  let e' : I → Fin (n+1) := fun j => if i = j then (e j).succ else (e j).castSucc
  refine mem_image.mpr ⟨e',mem_univ _,?_⟩
  have he (j) : a j ^ (e' j).val = (if i = j then a j else 1) * a j ^ (e j).val := by
    by_cases hh : i = j <;> simp [e',hh,pow_succ']
  unfold word
  simp_rw [he,prod_mul_distrib]
  simp

theorem box_growth {r : ℝ} (hr : 1 < r) :
    ∃ n : ℕ, 0 < n ∧ ((box a (n+1)).card:ℝ) ≤ r * (box a n).card := by
  by_contra! hn
  have hr' : 0 < r := by linarith
  have h (n : ℕ) (hp : 0 < n) : r^n ≤ r * (box a n).card := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h₀ : n = 0
      · subst n
        have h₁ : (1:ℝ) ≤ (box a 1).card := by exact_mod_cast box_pos a Nat.zero_lt_one
        rw [pow_one]
        exact le_mul_of_one_le_right hr'.le h₁
      · rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ((ih (by omega)).trans (hn n (by omega)).le) hr'.le
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card I) hr
  obtain ⟨n,hp,he⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/r by positivity)))).exists
  have hf : ((box a n).card:ℝ) ≤ (n:ℝ)^Fintype.card I := by exact_mod_cast box_size a n
  have hh := (h n hp).trans (mul_le_mul_of_nonneg_left hf hr'.le)
  have he' := (div_lt_div_iff₀ (pow_pos hr' n) hr').mp he
  linarith

theorem small_expansion (s : Finset D) (ε : ℝ) (he : 0 < ε) :
    ∃ F U : Finset D, 0 < F.card ∧ F ⊆ U ∧ (∀ q ∈ s, ∀ x ∈ F, q*x ∈ U) ∧
      (U.card:ℝ) ≤ (1+ε)*F.card := by
  let f := fun i : s => i.val
  obtain ⟨n,hn,h⟩ := box_growth f (show 1 < 1+ε by linarith)
  exact ⟨box f n,box f (n+1),box_pos _ hn,box_mono _ _,fun q hq => box_step f n ⟨q,hq⟩,h⟩

end Pythagorean.Spectrum
