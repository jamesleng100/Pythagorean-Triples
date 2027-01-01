import Pythagorean.BandSupport

/-!
# A positive definite majorant for a union of level intervals

Its size depends on the number of defects and centres. The overlap
coefficients admit the required representation on the character group
of the discrete positive rationals.
-/

noncomputable section

namespace Pythagorean.Bands

open Spectrum Finset
open scoped Classical

variable {U : D → ℝ} {A : Finset D} {B S : Finset ℝ} {R a : ℝ}

theorem slice_pos {T : Finset D} (B S : Finset ℝ) (hr : 0 ≤ R) (hA : A ⊆ T) :
    band U A R a ⊆ region U T (enlarge S B) R a := by
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  refine region_mem.mpr ⟨hA hx,0,mem_insert_self _ _,?_⟩
  rw [sub_zero]
  exact h.trans (by linarith)

theorem majorant (hb : ∀ q r, U (q*r) - U q - U r ∈ B)
    (hr : 0 ≤ R) (S : Finset ℝ) (X : Finset D)
    (hx : ∀ q ∈ X, Within S R (U q)) :
    ∃ F : Finset D, 0 < F.card ∧
      (∀ q ∈ X, 1/(4*((S.card:ℝ)*B.card+1)) ≤ coefficient F q) ∧
      ∀ n m : D, 0 < coefficient F (n/m) →
        Within (gaps (enlarge S B) B) (4*R) (U n-U m) := by
  let g := fun i : X => i.val
  obtain ⟨n,hp,hs⟩ := peak_step g U hr
  let A := box g n
  let T := box g (n+1)
  let k := peak U A R
  obtain ⟨a,ha⟩ := peak_attained U A R
  let F := region U T (enlarge S B) R a
  have hle : k ≤ F.card := ha.symm.trans_le
    (card_le_card (slice_pos B S hr (box_mono g n)))
  have hf : 0 < F.card := hp.trans_le hle
  have hu : F.card ≤ (S.card * B.card + 1) * (2 * (2*k)) :=
    (region_size U T _ R a).trans (Nat.mul_le_mul (enlarge_size S B) (Nat.mul_le_mul_left _ hs))
  refine ⟨F,hf,fun q hq => ?_,fun _ _ => supported hb⟩
  have hq' : k ≤ (inside F q).card := ha.symm.trans_le
    (inside_size hr (box_mono g n) (box_step g n ⟨q,hq⟩) hb (hx q hq))
  rw [coefficient,div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hf),one_mul]
  have hh := hu.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ hq')))
  have ht : (F.card:ℝ) ≤ (S.card * (B.card:ℝ) + 1) * (2 * (2*(inside F q).card)) := by
    exact_mod_cast hh
  exact ht.trans_eq (by ring)

end Pythagorean.Bands

