import Pythagorean.CubeDirection

/-!
# Lists of bounded factors with directions transverse to a designated form
-/

noncomputable section

namespace Pythagorean.Cube

open Finset
open scoped ComplexConjugate

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def Transverse (L : X →+ Y) (g : X → ℂ) :=
  (∀ x, ‖g x‖ ≤ 1) ∧ ∃ v : Y →+ X, (∀ t, L (v t) = t) ∧ ∀ x t, g (x+v t) = g x

inductive Factors (L : X →+ Y) : ℕ → (X → ℂ) → Prop
  | unit : Factors L 0 1
  | cons {n : ℕ} {f g : X → ℂ} : Transverse L f → Factors L n g → Factors L (n+1) (f*g)

variable {L : X →+ Y} {f g : X → ℂ} {m n : ℕ}

theorem Transverse.derivative (hf : Transverse L f) (h : X) : Transverse L (diff h f) := by
  obtain ⟨hb,v,hv,he⟩ := hf
  refine ⟨fun x => ?_,v,hv,fun x t => ?_⟩
  · rw [diff,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (hb _) (norm_nonneg _) (hb _)
  rw [diff,diff,add_right_comm,he,he]

theorem diff_mul (f g : X → ℂ) (h : X) : diff h (f*g) = diff h f * diff h g := by
  funext x
  simp only [diff,Pi.mul_apply,map_mul]
  ring

theorem Factors.single (hf : Transverse L f) : Factors L 1 f := by
  simpa only [mul_one] using Factors.cons hf Factors.unit

theorem Factors.view (h : Factors L (n+1) g) :
    ∃ a b, g = a*b ∧ Transverse L a ∧ Factors L n b := by
  cases h with
  | cons h₁ h₂ => exact ⟨_,_,rfl,h₁,h₂⟩

theorem Factors.mul (hf : Factors L m f) (hg : Factors L n g) : Factors L (m+n) (f*g) := by
  induction hf with
  | unit => simpa using hg
  | @cons l a b ha _ ih =>
    rw [Nat.succ_add,mul_assoc]
    exact Factors.cons ha ih

theorem Factors.derivative (hf : Factors L m f) (h : X) : Factors L m (diff h f) := by
  induction hf with
  | unit =>
    rw [show diff h (1 : X → ℂ) = 1 by funext x; simp [diff]]
    exact Factors.unit
  | cons ha _ ih =>
    rw [diff_mul]
    exact Factors.cons (ha.derivative h) ih

theorem Factors.pad (hf : Factors L m f) (hm : m ≤ n) {v : Y →+ X} (hv : ∀ t, L (v t) = t) :
    Factors L n f := by
  induction n, hm using Nat.le_induction with
  | base => exact hf
  | succ l _ ih =>
    have hh : Transverse L 1 := ⟨fun _ => by simp,v,hv,fun _ _ => rfl⟩
    simpa only [one_mul] using Factors.cons hh ih

theorem Factors.prod {I : Type} (s : Finset I) (p : I → X → ℂ)
    (h : ∀ i ∈ s, Transverse L (p i)) : Factors L s.card (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Factors.unit (L := L))
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,prod_insert hi]
    exact Factors.cons (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

end Pythagorean.Cube

