import Pythagorean.LocalMass
import Pythagorean.JointResidue

/-!
# Uniformity of the second coordinate of a Chinese remainder decomposition
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Pythagorean.Cube Filter Concentration
open scoped Classical Topology

variable {Q R : ℕ} {L : Eight → Lattice}

theorem crt_reduce (h : Q.Coprime R) (z : Lattice) :
    crt h (reduce (Q*R) z) = (reduce Q z,reduce R z) := by
  change (((ZMod.chineseRemainder h z.1).1,(ZMod.chineseRemainder h z.2).1),
    ((ZMod.chineseRemainder h z.1).2,(ZMod.chineseRemainder h z.2).2)) = _
  rw [map_intCast,map_intCast]
  rfl

def fine (h : Q.Coprime R) (r : Plane Q) (t : Plane R) : Plane (Q*R) :=
  (crt h).symm (r,t)

theorem fine_points (h : Q.Coprime R) (L : Eight → Lattice) (r : Plane Q) (t : Plane R)
    (N : ℕ) : points L (fine h r t) N =
      (points L r N).filter (fun z => reduce R z = t) := by
  ext z
  simp only [points,mem_filter,fine,Equiv.eq_symm_apply,crt_reduce,Prod.mk.injEq,and_assoc]

variable [NeZero R]

theorem sum_fine (h : Q.Coprime R) (L : Eight → Lattice) (r : Plane Q) (N : ℕ) :
    ∑ t : Plane R, mass L (fine h r t) N = mass L r N := by
  simp only [mass,← sum_div,fine_points]
  congr 1
  simpa using sum_classes (points L r N) (reduce R) (fun _ => (1:ℝ))

theorem fine_limit (hL : Separate L) (h : Q.Coprime R) (r : Plane Q) (t : Plane R) :
    Tendsto (fun N => mass L (fine h r t) N - mass L r N / Fintype.card (Plane R))
      atTop (𝓝 0) := by
  have ht := tendsto_finsetSum univ fun s : Plane R => fun _ =>
    mass_diff hL (fine h r t) (fine h r s)
  have hu := ht.div_const (Fintype.card (Plane R):ℝ)
  have hc : (Fintype.card (Plane R):ℝ) ≠ 0 := by positivity
  simpa only [sum_sub_distrib,sum_const_zero,zero_div,sum_const,card_univ,nsmul_eq_mul,
    sum_fine,sub_div,mul_div_cancel_left₀ _ hc] using hu

end Pythagorean.Residues

