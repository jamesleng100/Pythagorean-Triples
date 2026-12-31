import Pythagorean.FiniteMean

/-!
# Counting preimages by an auxiliary finite coordinate
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem flag_of_injection [Nonempty J] (f : I → J) (g : I → K)
    (h : Function.Injective fun i => (f i,g i)) (p : J → Prop) :
    avg (fun i => flag (p (f i))) ≤ avg (fun j => flag (p j)) *
      ((Fintype.card J:ℝ) * Fintype.card K / Fintype.card I) := by
  have hi : (univ.filter fun i => p (f i)).card ≤ (univ.filter p).card * Fintype.card K := by
    have hs : (univ.filter fun i => p (f i)).image (fun i => (f i,g i)) ⊆
        (univ.filter p) ×ˢ (univ : Finset K) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,mem_univ _⟩
    simpa only [card_image_of_injective _ h,card_product,card_univ] using card_le_card hs
  rw [avg_flag,avg_flag]
  have ht : (Fintype.card J:ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ ht]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg _)

theorem upper_error [Nonempty J] {f : I → J} {g : I → K}
    (h : Function.Injective fun i => (f i,g i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : (Fintype.card J:ℝ) * Fintype.card K / Fintype.card I ≤ 1+ε) (p : J → Prop) :
    avg (fun i => flag (p (f i))) ≤ avg (fun j => flag (p j)) + ε := by
  have h₀ : 0 ≤ avg (fun j => flag (p j)) := avg_nonneg fun j => (flag_bounds _).1
  have h₁ : avg (fun j => flag (p j)) ≤ 1 := avg_le fun j => (flag_bounds _).2
  refine (flag_of_injection f g h p).trans ((mul_le_mul_of_nonneg_left hbound h₀).trans ?_)
  nlinarith

theorem abs_error [Nonempty I] [Nonempty J] {f : I → J} {g : I → K}
    (h : Function.Injective fun i => (f i,g i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : (Fintype.card J:ℝ) * Fintype.card K / Fintype.card I ≤ 1+ε) (p : J → Prop) :
    |avg (fun i => flag (p (f i))) - avg (fun j => flag (p j))| ≤ ε := by
  have hp (x : Prop) : flag (¬x) = 1 - flag x := by by_cases hx : x <;> simp [flag,hx]
  have h₁ := upper_error h hε hbound p
  have h₂ := upper_error h hε hbound (fun j => ¬p j)
  simp only [hp,avg_sub,avg_const] at h₂
  rw [abs_le]
  constructor <;> linarith

end Pythagorean.Concentration
