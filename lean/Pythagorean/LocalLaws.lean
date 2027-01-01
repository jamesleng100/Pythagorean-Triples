import Pythagorean.LocalInterval
import Pythagorean.PrincipalTensor

/-!
# The scalar laws of an arithmetic function on the polygon and interval
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Pythagorean.Cube Sieve
open scoped Classical

variable {Q R N : ℕ} {G : Type} [CommGroup G] {L : Eight → Lattice} {z : Lattice}

def lineNat (L : Eight → Lattice) (z : Lattice) (i : Eight) := (dot (L i) z).toNat

theorem line_nat (hz : z ∈ sample L N) (i : Eight) :
    0 < lineNat L z i ∧ lineNat L z i ≤ 2*N ∧ (lineNat L z i : ℤ) = dot (L i) z := by
  have hh := (mem_filter.mp hz).2 i
  unfold lineNat
  omega

theorem line_cast (R : ℕ) (hz : z ∈ sample L N) (i : Eight) :
    (lineNat L z i : ZMod R) = project R (L i) (reduce R z) := by
  rw [project_reduce,← (line_nat hz i).2.2,Int.cast_natCast]

def corrLaw (L : Eight → Lattice) (r : Plane Q) (N : ℕ) (T : ℕ → G)
    (ψ : Eight → G →* Circle) :=
  (∑ z ∈ points L r N, ∏ i, (ψ i (T (lineNat L z i)):ℂ)) / (scale N:ℂ)

def intLaw (N : ℕ) (T : ℕ → G) (ψ : G →* Circle) :=
  coefficient (fun n : Interval N => T n.val) ψ

def diffLaw (L : Eight → Lattice) (r : Plane Q) (N : ℕ) (T : ℕ → G)
    (ψ : Eight → G →* Circle) :=
  corrLaw L r N T ψ - (∏ i, intLaw N T (ψ i)) * total L r N 1

def model (V : D →* G) (W : ZMod R → G) (n : ℕ) := W (n:ZMod R) * V (posNat n)

def scalar (W : ZMod R → G) (ψ : G →* Circle) (a : ZMod R) : ℂ := ψ (W a)

def weightAt (L : Eight → Lattice) (w : Eight → ZMod R → ℂ) (t : Plane R) :=
  ∏ i, w i (project R (L i) t)

theorem corr_model (L : Eight → Lattice) (r : Plane Q) (N : ℕ)
    (V : D →* G) (W : ZMod R → G) (ψ : Eight → G →* Circle) :
    corrLaw L r N (model V W) ψ = weighted L r N (fun i => (ψ i).comp V)
      (weightAt L (fun i => scalar W (ψ i))) := by
  unfold corrLaw weighted
  refine congrArg (· / (scale N:ℂ)) (sum_congr rfl fun z hz => ?_)
  rw [weightAt,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [model,line_cast R (mem_filter.mp hz).1,map_mul,Circle.coe_mul]
  rfl

theorem law_model (N : ℕ) (V : D →* G) (W : ZMod R → G) (ψ : G →* Circle) :
    intLaw N (model V W) ψ = weightedInt N (ψ.comp V) (scalar W ψ) := by
  simp only [intLaw,coefficient,model,map_mul,Circle.coe_mul,weightedInt,MonoidHom.comp_apply,
    scalar]

theorem norm_weight (L : Eight → Lattice) (W : ZMod R → G) (ψ : Eight → G →* Circle)
    (t : Plane R) : ‖weightAt L (fun i => scalar W (ψ i)) t‖ ≤ 1 := by
  simp [weightAt,norm_prod,scalar,Circle.norm_coe]

theorem norm_scalar (W : ZMod R → G) (ψ : G →* Circle) (a : ZMod R) :
    ‖scalar W ψ a‖ ≤ 1 := (Circle.norm_coe _).le

end Pythagorean.Residues

