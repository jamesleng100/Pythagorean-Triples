import Pythagorean.PrincipalIndependent

/-!
# Two changes of status in the same interval
-/

noncomputable section

namespace Pythagorean.Principal.Tree

open Set Function
open scoped Classical

variable {I G : Type} [CommGroup G] {μ : Mass (I → G)} {η ε : ℝ}
    (T : Tree I G) {i j : I} {k l : ℕ}

def rare (μ : Mass (I → G)) (η : ℝ) (i : I) (k : ℕ) :=
  {x | Light μ η i (T.prefixAt k i) x}

def crossing (μ : Mass (I → G)) (η : ℝ) (i : I) (k l : ℕ) :=
  T.rare μ η i l \ T.rare μ η i k

theorem rare_mono (i : I) (h : k ≤ l) : T.rare μ η i k ⊆ T.rare μ η i l :=
  fun _ hx => light_mono hx (T.smaller i h)

theorem crossing_mass (μ : Mass (I → G)) (η : ℝ) (i : I) (h : k ≤ l) :
    μ (T.crossing μ η i k l) = μ (T.rare μ η i l) - μ (T.rare μ η i k) := by
  have he := μ.split (T.rare μ η i l) (T.rare μ η i k)
  rw [inter_eq_right.mpr (T.rare_mono i h)] at he
  rw [crossing,he,add_sub_cancel_left]

theorem crossing_fibre (μ : Mass (I → G)) (η : ℝ) (i : I) (k l : ℕ) (x : I → G) :
    fibre i (T.crossing μ η i k l) x = T.crossing μ η i k l := by
  ext y
  change (Light μ η i _ (update x i (y i)) ∧ ¬Light μ η i _ (update x i (y i))) ↔
    (Light μ η i _ y ∧ ¬Light μ η i _ y)
  simp only [Light,Heavy,update_self]

theorem crossing_ignores (μ : Mass (I → G)) (η : ℝ) (k l : ℕ) (h : i ≠ j) :
    Ignores i (T.crossing μ η j k l) := by
  intro x a
  change (Light μ η j _ (update x i a) ∧ ¬Light μ η j _ (update x i a)) ↔
    (Light μ η j _ x ∧ ¬Light μ η j _ x)
  simp only [Light,Heavy,update_of_ne h.symm]

theorem pair_bound (hm : Independent μ) (h : i ≠ j) (he : 0 ≤ ε)
    (hi : μ (T.crossing μ η i k l) ≤ ε) (hj : μ (T.crossing μ η j k l) ≤ ε) :
    μ (T.crossing μ η i k l ∩ T.crossing μ η j k l) ≤ ε^2 := by
  rw [sq]
  exact (hm.slice i _ _ ε (T.crossing_ignores μ η k l h)
    (fun x => by rw [T.crossing_fibre]; exact hi)).trans (mul_le_mul_of_nonneg_left hj he)

def crossCost (η : ℝ) := (heavyCost η+1+1)*(heavyCost η+1)

theorem crossing_control (hm : μ univ = 1) (he : 0 < η) (i : I) (k l : ℕ) :
    Control (crossCost η) (T.crossing μ η i k l) :=
  (control_light hm he i (T.prefixAt l i)).inter
    (control_light hm he i (T.prefixAt k i)).compl (by unfold heavyCost; positivity)

end Pythagorean.Principal.Tree

