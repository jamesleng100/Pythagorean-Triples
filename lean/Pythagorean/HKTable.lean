import Pythagorean.HKCube
import Pythagorean.HKSymbol

/-!
# Restricting every vertex of a cube to an affine line in its shift variables
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {d : ℕ} {ha : Algebra S d}

abbrev Table (S : Scale) := (i : ℕ) → S.G i → S.G i → Circle

def Profile (ha : Algebra S d) (F : S.Table) (P : ℕ → Symbol ha) :=
  ∀ (a : ℕ) (x : S.Vec), symbol ha (fun i t => F i t (a*t + x i)) = P a

def nextTable (F : S.Table) (h : S.Vec) : S.Table :=
  fun i t x => F i t (x+(h i+t)) / F i t x

def row (F : S.Table) (i : ℕ) (t x : S.G i) : ℂ := F i t x

variable {F : S.Table} {P : ℕ → Symbol ha}

theorem Profile.delta (hf : Profile ha F P) (h : S.Vec) :
    Profile ha (nextTable F h) (Poly.jump P) := by
  intro a x
  have he : (fun i t => nextTable F h i t (a*t + x i) : S.Ph) =
      (fun i t => F i t (((a+1:ℕ):S.G i)*t + (x+h) i) : S.Ph) /
      (fun i t => F i t (a*t + x i) : S.Ph) := by
    funext i t
    simp only [nextTable,Pi.div_apply,Pi.add_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [show (a:S.G i)*t + x i + (h i+t) = a*t + t + (x i+h i) by abel]
  rw [he,symbol_div,hf (a+1) (x+h),hf a x]
  rfl

theorem table_mean (u : S.Arr) (R : (i : ℕ) → S.G i → S.G i → ℂ)
    (h : ∀ x : S.Vec, Tendsto (fun i => cmean fun t => u i t * R i t (x i)) S.U (𝓝 0)) :
    Tendsto (fun i => cmean fun t => u i t * cmean (R i t)) S.U (𝓝 0) := by
  have he (i : ℕ) : cmean (fun t => u i t * cmean (R i t)) =
      cmean (fun x => cmean fun t => u i t * R i t x) := by
    simp_rw [← Sieve.mean_mul]
    exact exchange _
  simp_rw [he]
  exact silent_of_all _ h

theorem table_diff (F : S.Table) (h : S.Vec) (i : ℕ) (t : S.G i) :
    row (nextTable F h) i t = diff (h i+t) (row F i t) := by
  funext x
  simp only [row,nextTable,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,diff]

end Pythagorean.Cube.Scale
