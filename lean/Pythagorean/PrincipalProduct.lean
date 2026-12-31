import Pythagorean.PrincipalIndependent
import Pythagorean.PrincipalSamples

/-!
# Independent draws with slot-dependent label maps
-/

noncomputable section

namespace Pythagorean.Principal

open Function Concentration Set
open scoped Classical

variable {I X G : Type} [Fintype I] [Fintype X] (p : I → X → G)

def draws (x : I → X) (i : I) := p i (x i)

def product := empirical (draws p)

omit [Fintype I] [Fintype X] in
theorem draws_update (i : I) (x : I → X) (a : X) :
    draws p (update x i a) = update (draws p x) i (p i a) := by
  ext j
  by_cases hj : j = i <;> simp [draws,hj]

variable [Nonempty X]

theorem product_independent : Independent (product p) := by
  refine ⟨empirical_total _,?_⟩
  intro i E B r hb hs
  have h (x : I → X) : avg (fun a => flag (draws p (update x i a) ∈ E)) ≤ r := by
    simp only [draws_update]
    rw [← marginal_average i (fun a => flag (update (draws p x) i (p i a) ∈ E))]
    exact hs (draws p x)
  change avg (fun x => flag (draws p x ∈ E ∩ B)) ≤ r * avg (fun x => flag (draws p x ∈ B))
  rw [refresh_average i (fun x => flag (draws p x ∈ E ∩ B)),← avg_mul]
  apply avg_mono
  intro x
  have he (a : X) : draws p (update x i a) ∈ B ↔ draws p x ∈ B := by
    rw [draws_update,hb]
  by_cases hx : draws p x ∈ B
  · simpa only [mem_inter_iff,he,hx,and_true,flag,if_true,mul_one] using h x
  simp only [mem_inter_iff,he,hx,and_false,flag,if_false,mul_zero,avg_const,le_refl]

theorem product_marginal [CommGroup G] (i : I) (H : Subgroup G) (a : G) :
    product p (cell i H a) = empirical (p i) {b | Same H b a} :=
  marginal_average i (fun x => flag (Same H (p i x) a))

end Pythagorean.Principal

