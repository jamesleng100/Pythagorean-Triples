import Pythagorean.JointResidue
import Pythagorean.ProjectionBound

/-!
# A deterministic relation tested on two independent draws

Exchange the high inputs of two independent samples. On good
samples the first label of the original draw lies in a short list
determined by the high inputs of the other draw.
-/

noncomputable section

namespace Pythagorean.Sieve

open Concentration Bohr Set
open scoped Classical

variable {G I J : Type} [Fintype I] [Nonempty I] [Fintype J]

theorem sample_bound (τ : I × I ≃ I × I) (E B : I → Prop)
    (a : I → G) (predict : I → J → G) {ε : ℝ}
    (h : ∀ x y, E (τ (x,y)).1 → ¬ B (τ (x,y)).1 → ¬ B x → ∃ j, a x = predict y j)
    (ha : ∀ b, avg (fun i => flag (a i = b)) ≤ ε) :
    avg (fun i => flag (E i)) ≤
      2 * avg (fun i => flag (B i)) + Fintype.card J * ε := by
  let hit := fun p : I × I => ∑ j, flag (a p.1 = predict p.2 j)
  have hh : avg hit ≤ Fintype.card J * ε := by
    rw [← avg_equiv (Equiv.prodComm I I),avg_prod]
    apply avg_le
    intro y
    change avg (fun x => ∑ j : J, flag (a x = predict y j)) ≤ _
    rw [avg_sum Finset.univ (fun j x => flag (a x = predict y j))]
    exact (Finset.sum_le_sum (fun j _ => ha (predict y j))).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
  have hx (C : I → Prop) :
      avg (fun p : I × I => flag (C (τ p).1)) = avg (fun i => flag (C i)) := by
    rw [avg_equiv τ (fun p => flag (C p.1)),avg_prod]
    simp only [avg_const]
  have he : avg (fun p : I × I => flag (E (τ p).1)) ≤
      avg (fun p : I × I => flag (B (τ p).1) + flag (B p.1) + hit p) := by
    apply avg_mono
    rintro ⟨x,y⟩
    have hn : 0 ≤ hit (x,y) := Finset.sum_nonneg fun _ _ => (flag_bounds _).1
    have hb := (flag_bounds (B x)).1
    have hc := (flag_bounds (B (τ (x,y)).1)).1
    by_cases hd : E (τ (x,y)).1
    · refine (flag_bounds _).2.trans ?_
      by_cases hv : B (τ (x,y)).1
      · rw [flag,if_pos hv]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hb) hn
      by_cases hw : B x
      · have hw' : flag (B x) = 1 := by simp [flag,hw]
        exact le_add_of_le_of_nonneg (hw'.symm.le.trans (le_add_of_nonneg_left hc)) hn
      obtain ⟨j,hj⟩ := h x y hd hv hw
      have hl : 1 ≤ hit (x,y) := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun j => flag (a x = predict y j)) (fun _ _ => (flag_bounds _).1)
          (Finset.mem_univ j))
        simp [flag,hj]
      exact hl.trans (le_add_of_nonneg_left (add_nonneg hc hb))
    · rw [flag,if_neg hd]
      exact add_nonneg (add_nonneg hc hb) hn
  rw [hx,avg_add,avg_add,hx,avg_prod (fun p : I × I => flag (B p.1))] at he
  simp only [avg_const] at he
  linarith

theorem rule_of_determines [CommGroup G] {E : Set Param} {η : D → G}
    (h : Determines η E) : ∃ f : G → G, ∀ p ∈ E, η (legOne p) = f (η (legTwo p)) := by
  let good := fun b => ∃ p ∈ E, η (legTwo p) = b
  let f := fun b => if hb : good b then η (legOne hb.choose) else 1
  refine ⟨f,fun p hp => ?_⟩
  have hb : good (η (legTwo p)) := ⟨p,hp,rfl⟩
  rw [show f (η (legTwo p)) = η (legOne hb.choose) by unfold f; rw [dif_pos hb]]
  exact h p hp _ hb.choose_spec.1 hb.choose_spec.2.symm

end Pythagorean.Sieve

