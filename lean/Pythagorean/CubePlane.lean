import Pythagorean.CubeFactors
import Pythagorean.LineSeparation

/-!
# Directions for integral linear forms in a finite plane
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian

abbrev Plane (M : ℕ) := ZMod M × ZMod M

def reduce (M : ℕ) (z : Lattice) : Plane M := (z.1,z.2)

def project (M : ℕ) (a : Lattice) : Plane M →+ ZMod M where
  toFun x := (a.1:ZMod M)*x.1+(a.2:ZMod M)*x.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add]; ring

theorem project_reduce (M : ℕ) (a z : Lattice) :
    project M a (reduce M z) = (dot a z : ZMod M) := by
  simp [project,reduce,dot]

variable {M : ℕ} [Fact M.Prime] {a b : Lattice}

def direction (M : ℕ) [Fact M.Prime] (a b : Lattice) : ZMod M →+ Plane M where
  toFun t := ((b.2:ZMod M)*t/(det a b:ZMod M), -(b.1:ZMod M)*t/(det a b:ZMod M))
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

theorem direction_fst (h : det a b ≠ 0) (hb : (det a b).natAbs < M) (t : ZMod M) :
    project M a (direction M a b t) = t := by
  have hh : (det a b : ZMod M) ≠ 0 := by
    intro he
    apply hb.not_ge
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
    have h' : M ∣ (det a b).natAbs := by
      obtain ⟨c,hc⟩ := hdiv
      rw [hc,Int.natAbs_mul,Int.natAbs_natCast]
      exact dvd_mul_right _ _
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr h) h'
  change (a.1:ZMod M) * ((b.2:ZMod M)*t/(det a b:ZMod M)) +
    a.2 * (-(b.1:ZMod M)*t/(det a b:ZMod M)) = t
  field_simp
  simp only [det,Int.cast_sub,Int.cast_mul]
  ring

theorem direction_snd (a b : Lattice) (t : ZMod M) :
    project M b (direction M a b t) = 0 := by
  change (b.1:ZMod M) * ((b.2:ZMod M)*t/(det a b:ZMod M)) +
    b.2 * (-(b.1:ZMod M)*t/(det a b:ZMod M)) = 0
  ring

theorem transverse_form (h : det a b ≠ 0) (hb : (det a b).natAbs < M)
    (g : ZMod M → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    Transverse (project M a) (fun x => g (project M b x)) :=
  ⟨fun _ => hg _,direction M a b,direction_fst h hb,fun x t => by
    simp only [map_add,direction_snd,add_zero]⟩

end Pythagorean.Cube

