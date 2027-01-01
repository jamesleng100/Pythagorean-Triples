import Pythagorean.LocalLaws

/-!
# Complete character averages of products over coprime moduli
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Pythagorean.Cube Concentration Sieve Finset
open scoped Classical

variable {Q R : ℕ} {G : Type} [CommGroup G]

def merge (h : Q.Coprime R) (U : ZMod Q → G) (W : ZMod R → G) (x : ZMod (Q*R)) :=
  U (ZMod.chineseRemainder h x).1 * W (ZMod.chineseRemainder h x).2

theorem merge_cast (h : Q.Coprime R) (U : ZMod Q → G) (W : ZMod R → G) (n : ℕ) :
    merge h U W n = U n * W n := by
  rw [merge,map_natCast]
  rfl

theorem mean_split {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (e : X ≃ Y × Z) (f : Y → ℂ) (g : Z → ℂ) :
    cmean (fun x => f (e x).1 * g (e x).2) = cmean f * cmean g := by
  let F := fun x : Y × Z => f x.1 * g x.2
  have he : cmean (fun x => f (e x).1 * g (e x).2) = cmean F := by
    rw [cmean,cmean,Fintype.card_congr e]
    exact congrArg (· / (Fintype.card (Y × Z):ℂ)) (Equiv.sum_comp e F)
  rw [he,mean_prod]
  simp only [F,Sieve.mean_mul,mean_mul_right]

theorem projection_crt (h : Q.Coprime R) (a : Lattice) (x : Plane (Q*R)) :
    ZMod.chineseRemainder h (project (Q*R) a x) =
      (project Q a (crt h x).1,project R a (crt h x).2) := by
  obtain ⟨z,rfl⟩ : ∃ z, reduce (Q*R) z = x := ⟨_,reduce_back x⟩
  rw [crt_reduce]
  simp only [project_reduce,map_intCast]
  rfl

variable [NeZero Q] [NeZero R]

theorem merge_joint (h : Q.Coprime R) (U : ZMod Q → G) (W : ZMod R → G)
    (L : Eight → Lattice) (ψ : Eight → G →* Circle) :
    cmean (weightAt L (fun i => scalar (merge h U W) (ψ i))) =
      cmean (weightAt L (fun i => scalar U (ψ i))) *
        cmean (weightAt L (fun i => scalar W (ψ i))) := by
  rw [← mean_split (crt h)]
  refine congrArg cmean (funext fun x => ?_)
  simp only [weightAt,scalar,merge,projection_crt,map_mul,Circle.coe_mul,prod_mul_distrib]

theorem merge_single (h : Q.Coprime R) (U : ZMod Q → G) (W : ZMod R → G)
    (ψ : G →* Circle) :
    cmean (scalar (merge h U W) ψ) = cmean (scalar U ψ) * cmean (scalar W ψ) := by
  rw [← mean_split (ZMod.chineseRemainder h).toEquiv]
  refine congrArg cmean (funext fun x => ?_)
  rw [scalar,merge,map_mul,Circle.coe_mul]
  rfl

end Pythagorean.Residues

