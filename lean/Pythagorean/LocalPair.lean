import Pythagorean.CubePlane
import Pythagorean.JointResidue

/-!
# Chinese remainder factors give pairwise independence above the determinants
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Pythagorean.Cube Sieve Concentration

variable {M p : ℕ} {a b : Lattice}

theorem unit_det (hp : p.Prime) (hd : det a b ≠ 0) (hs : (det a b).natAbs < p)
    (H : ℕ) : IsUnit (det a b : ZMod (p^H)) := by
  have hc : (det a b).natAbs.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun h => hs.not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) h)).symm
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_right H)
  have he : det a b = ((det a b).natAbs:ℤ) ∨ det a b = -((det a b).natAbs:ℤ) := by omega
  rcases he with h|h
  · rw [h,Int.cast_natCast]
    exact hu
  rw [h,Int.cast_neg,Int.cast_natCast]
  exact hu.neg

def pairMap (M : ℕ) (a b : Lattice) (x : Plane M) : Plane M :=
  (project M a x,project M b x)

theorem pair_injective (h : IsUnit (det a b : ZMod M)) :
    Function.Injective (pairMap M a b) := by
  obtain ⟨u,hu⟩ := h
  have cancel {x y : ZMod M} (he : (det a b:ZMod M)*x = (det a b:ZMod M)*y) : x=y := by
    rw [← hu] at he
    simpa only [← mul_assoc,u.inv_mul,one_mul] using
      congrArg (fun t : ZMod M => (↑(u⁻¹):ZMod M)*t) he
  have hx (z : Plane M) : (det a b:ZMod M)*z.1 =
      (b.2:ZMod M)*project M a z - (a.2:ZMod M)*project M b z := by
    simp [project,det]
    ring
  have hy (z : Plane M) : (det a b:ZMod M)*z.2 =
      (a.1:ZMod M)*project M b z - (b.1:ZMod M)*project M a z := by
    simp [project,det]
    ring
  intro z w he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext (cancel (by rw [hx,hx,h₁,h₂])) (cancel (by rw [hy,hy,h₁,h₂]))

variable [NeZero M]

def pairEquiv (h : IsUnit (det a b : ZMod M)) : Plane M ≃ Plane M :=
  Equiv.ofBijective (pairMap M a b)
    ⟨pair_injective h,Finite.surjective_of_injective (pair_injective h)⟩

theorem pair_mean (h : IsUnit (det a b : ZMod M)) (f g : ZMod M → ℝ) :
    avg (fun x => f (project M a x) * g (project M b x)) = avg f * avg g :=
  (avg_equiv (pairEquiv h) (fun y => f y.1 * g y.2)).trans (avg_independent f g)

theorem single_mean (h : IsUnit (det a b : ZMod M)) (f : ZMod M → ℂ) :
    cmean (fun x => f (project M a x)) = cmean f := by
  let g := fun y : Plane M => f y.1
  have he : cmean (fun x => f (project M a x)) = cmean g :=
    congrArg (· / (Fintype.card (Plane M):ℂ)) (Equiv.sum_comp (pairEquiv h) g)
  rw [he,mean_prod]
  simp only [g,mean_const]

end Pythagorean.Residues

