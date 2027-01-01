import Pythagorean.SpreadCount
import Pythagorean.LocalPrime

/-!
# Separating finitely many nonzero integers modulo a prime power
-/

noncomputable section

namespace Pythagorean.Spacing

open Gaussian Principal Finset Pythagorean.Cube Filter
open scoped Classical

variable {p Q M R : ℕ} {L : Eight → Lattice}

theorem finite_precision {I : Type} [Fintype I] (hp : p.Prime) (f : I → ℤ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ i, f i ≠ 0 → (f i : ZMod (p^b)) ≠ 0 := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  have hi := ht.eventually (eventually_gt_atTop (univ.sup fun i => (f i).natAbs))
  obtain ⟨b,hb,h⟩ := ((eventually_ge_atTop 2).and hi).exists
  refine ⟨b,hb,fun i hf he => ?_⟩
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have h' : p^b ∣ (f i).natAbs := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  have hu : (f i).natAbs ≤ univ.sup fun j => (f j).natAbs :=
    le_sup (f := fun j => (f j).natAbs) (mem_univ i)
  exact (hu.trans_lt h).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hf) h')

def read (R : ℕ) (a : Lattice) (x : Plane Q) : ZMod R :=
  (project Q a x).val

theorem read_cast [NeZero Q] (hd : R ∣ Q) (a : Lattice) (x : Plane Q) :
    read R a x = ZMod.castHom hd (ZMod R) (project Q a x) := by
  simpa only [map_natCast,read] using
    congrArg (ZMod.castHom hd (ZMod R)) (ZMod.natCast_zmod_val (project Q a x))

def slide (Q : ℕ) (v : Lattice) (t : Fin M) : Plane Q :=
  reduce Q ((t.val:ℤ)*v.1,(t.val:ℤ)*v.2)

theorem along [NeZero Q] (hd : R ∣ Q) (x : Plane Q) (a v : Lattice) (t : Fin M) :
    read R a (x + slide Q v t) = read R a x + (t.val:ZMod R) * ↑(dot a v) := by
  rw [read_cast hd,read_cast hd,map_add,map_add,slide,project_reduce,map_intCast]
  simp only [dot,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  ring

def normal (v : Lattice) : Lattice := (v.2,-v.1)

theorem along_det [NeZero Q] (hd : R ∣ Q) (x : Plane Q) (a v : Lattice) (t : Fin M) :
    read R a (x + slide Q (normal v) t) = read R a x + (t.val:ZMod R) * ↑(det a v) := by
  rw [along hd]
  simp [dot,normal,det,sub_eq_add_neg]

theorem apart {m : ℕ} {a b : Fin m} (hab : a ≠ b) : (a.val:ℤ) - b.val ≠ 0 :=
  sub_ne_zero.mpr (fun he => hab (Fin.ext (by exact_mod_cast he)))

def other (i : Eight) : Eight := (i.1,!i.2)

theorem det_ne (hL : Separate L) (i : Eight) : det (L i) (L (other i)) ≠ 0 := by
  refine hL _ _ fun he => ?_
  have ha := congrArg Prod.snd he
  cases hi : i.2 <;> simp [other,hi] at ha

end Pythagorean.Spacing

