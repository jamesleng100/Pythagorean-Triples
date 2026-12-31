import Pythagorean.PrincipalOrbit
import Pythagorean.PairedForms

/-!
# Determination of one label by its seven partners

The coefficient of each paired term is a unit. Subtract two
successful rows and all terms but the designated one disappear
modulo the chosen submodule.
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Finset

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {η : D →* Rˣ} {c : Four → Rˣ} {v : Four → M} {W : Submodule R M}
    {x y : Eight → D}

def pair (x : Eight → D) (i : Four) := x (i,false) * x (i,true)

def term (η : D →* Rˣ) (c : Four → Rˣ) (v : Four → M) (x : Eight → D) (i : Four) :=
  (c i:R) • orbit η (v i) (pair x i)

def row (η : D →* Rˣ) (c : Four → Rˣ) (v : Four → M) (x : Eight → D) :=
  ∑ i, term η c v x i

theorem term_iff (i : Four) : term η c v x i - term η c v y i ∈ W ↔
    Same (stabilizes η (v i) W) (pair x i) (pair y i) := by
  rw [term,term,← smul_sub,use_unit,stabilizes_iff]

theorem row_stable (hx : row η c v x ∈ W)
    (h : ∀ j : Eight, Same (stabilizes η (v j.1) W) (x j) (y j)) :
    row η c v y ∈ W := by
  have hd : row η c v x - row η c v y ∈ W := by
    rw [row,row,← sum_sub_distrib]
    exact W.sum_mem fun i _ => (term_iff i).mpr (same_product (h (i,false)) (h (i,true)))
  simpa only [sub_sub_cancel] using W.sub_mem hx hd

theorem row_forced (hx : row η c v x ∈ W) (hy : row η c v y ∈ W)
    (j : Eight) (h : ∀ t : Eight, t ≠ j → Same (stabilizes η (v t.1) W) (x t) (y t)) :
    Same (stabilizes η (v j.1) W) (x j) (y j) := by
  let i := j.1
  let d := fun t => term η c v x t - term η c v y t
  have hd : (∑ t, d t) ∈ W := by
    rw [show (∑ t, d t) = row η c v x - row η c v y from
      sum_sub_distrib (term η c v x) (term η c v y)]
    exact W.sub_mem hx hy
  have hh : (∑ t ∈ univ.erase i, d t) ∈ W := by
    refine W.sum_mem fun t ht => (term_iff t).mpr ?_
    have hn (b : Bool) : (t,b) ≠ j := fun he => (mem_erase.mp ht).1 (congrArg Prod.fst he)
    exact same_product (h _ (hn false)) (h _ (hn true))
  have he : d i ∈ W := by
    have ht := W.sub_mem hd hh
    rwa [← sum_erase_add _ _ (mem_univ i),add_sub_cancel_left] at ht
  have hp := (term_iff (W := W) (η := η) (c := c) (v := v) (x := x) (y := y) i).mp he
  unfold pair at hp
  rcases j with ⟨t,b⟩
  cases b
  · exact cancel_partner hp (h (t,true) (by simp))
  rw [mul_comm (x _),mul_comm (y _)] at hp
  exact cancel_partner hp (h (t,false) (by simp))

end Pythagorean.Principal

