import Pythagorean.PrincipalCost

/-!
# Quantitative bounds for finite unions and intersections of tests
-/

noncomputable section

namespace Pythagorean.Principal

open Set
open scoped Classical

variable {G I : Type} [CommGroup G] {a : ℝ} {s : Finset I} {P : I → G → Prop}

theorem Control.all (ha : 0 ≤ a) (h : ∀ i ∈ s, Control a {x | P i x}) :
    Control (a^s.card) {x | ∀ i ∈ s, P i x} := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero]
    exact Control.coset (by simp [Cosetal])
  | @insert i s hi ih =>
    have he : {x | ∀ j ∈ insert i s, P j x} =
        {x | P i x} ∩ {x | ∀ j ∈ s, P j x} := by
      ext x
      simp
    rw [he,Finset.card_insert_of_notMem hi,pow_succ]
    exact (h i (by simp)).inter (ih (fun j hj => h j (by simp [hj]))) ha

theorem Control.any (ha : 0 ≤ a) (h : ∀ i ∈ s, Control a {x | P i x}) :
    Control ((a+1)^s.card+1) {x | ∃ i ∈ s, P i x} := by
  have he : {x | ∃ i ∈ s, P i x} = {x | ∀ i ∈ s, ¬P i x}ᶜ := by
    ext x
    simp
  rw [he]
  exact (Control.all (by positivity : 0 ≤ a+1) (P := fun i x => ¬ P i x)
    (fun i hi => (h i hi).compl)).compl

theorem Control.some_of_card {n : ℕ} (hn : s.card ≤ n)
    (ha : 0 ≤ a) (h : ∀ i ∈ s, Control a {x | P i x}) :
    Control ((a+1)^n+1) {x | ∃ i ∈ s, P i x} :=
  (Control.any ha h).enlarge (add_le_add (pow_le_pow_right₀ (by linarith) hn) le_rfl)

theorem Control.every [Fintype I] (ha : 0 ≤ a) (h : ∀ i, Control a {x | P i x}) :
    Control (a^Fintype.card I) {x | ∀ i, P i x} := by
  simpa only [Finset.card_univ,Finset.mem_univ,forall_const] using
    Control.all (P := P) (s := Finset.univ) ha (fun i _ => h i)

theorem Control.some [Fintype I] (ha : 0 ≤ a) (h : ∀ i, Control a {x | P i x}) :
    Control ((a+1)^Fintype.card I+1) {x | ∃ i, P i x} := by
  simpa only [Finset.card_univ,Finset.mem_univ,true_and] using
    Control.any (P := P) (s := Finset.univ) ha (fun i _ => h i)

end Pythagorean.Principal

