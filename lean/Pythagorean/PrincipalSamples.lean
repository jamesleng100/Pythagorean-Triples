import Pythagorean.PrincipalMass
import Pythagorean.JointResidue

/-!
# Finite sample laws and one-coordinate resampling
-/

noncomputable section

namespace Pythagorean.Principal

open Set Function Concentration
open scoped Classical

variable {I X G : Type} [Fintype X]

def empirical (f : X → G) : Mass G where
  val E := avg fun x => flag (f x ∈ E)
  empty := by simp [avg,flag]
  nonneg _ := avg_nonneg fun _ => (flag_bounds _).1
  add A B hd := by
    rw [← avg_add]
    apply avg_congr
    intro x
    by_cases h : f x ∈ A
    · have h' : f x ∉ B := disjoint_left.mp hd h
      simp [flag,h,h']
    simp [flag,h]

theorem empirical_total [Nonempty X] (f : X → G) : empirical f univ = 1 := by
  change avg (fun x => flag (f x ∈ univ)) = 1
  simp only [mem_univ,flag,if_true,avg_const]

def refresh (i : I) : ((I → X) × X) ≃ ((I → X) × X) :=
  let f := fun p : (I → X) × X => (update p.1 i p.2, p.1 i)
  have h : LeftInverse f f := by
    rintro ⟨x,a⟩
    simp [f]
  ⟨f,f,h,h⟩

variable [Fintype I] [Nonempty X]

theorem refresh_average (i : I) (f : (I → X) → ℝ) :
    avg f = avg (fun x : I → X => avg fun a => f (update x i a)) := by
  have he := avg_equiv (refresh (X := X) i) (fun p => f p.1)
  rw [avg_prod,avg_prod (fun p : (I → X) × X => f p.1)] at he
  simp only [avg_const] at he
  exact he.symm

theorem marginal_average (i : I) (f : X → ℝ) :
    avg (fun x : I → X => f (x i)) = avg f := by
  rw [refresh_average i (fun x => f (x i))]
  simp only [update_self,avg_const]

end Pythagorean.Principal

