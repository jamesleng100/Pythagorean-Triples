import Pythagorean.SpreadLabel

/-!
# Differences of times impose a quadratic relation on pairs of cells
-/

noncomputable section

namespace Pythagorean.Spacing

open Gaussian Principal Profiles Finset Pythagorean.Cube
open scoped Classical

variable {R : Type} [CommRing R] {p Q J H b : ℕ} {L : Eight → Lattice}

theorem pair_algebra (a b : R) (u v g : Rˣ) (m n s t : ℕ)
    (he : g^(m+n) = g^(s+t)) :
    a*↑(u*g^m) * (b*↑(v*g^n)) = b*↑(v*g^s) * (a*↑(u*g^t)) := by
  have hx := congrArg Units.val he
  rw [pow_add,pow_add,Units.val_mul,Units.val_mul] at hx
  simp only [Units.val_mul]
  linear_combination a*b*(u:R)*(v:R) * hx

def diff (L : Eight → Lattice) (p H b : ℕ) (i j : Four) (x : Plane Q) : ZMod (p^b) :=
  (pairedTime (times L p H x) j : ZMod (p^b)) - pairedTime (times L p H x) i

theorem cross_product (hp : p.Prime) (hb : 2 ≤ b) (hh : b ≤ H)
    {x w : Plane Q} {c : Labels p J} (hx : x ∈ safe L p J Q) (hw : w ∈ safe L p J Q)
    (hc : Fits L c x) (hd : Fits L c w) {i j : Four}
    (he : diff L p H b i j x = diff L p H b i j w) :
    paired L (p^b) x j * paired L (p^b) w i =
      paired L (p^b) x i * paired L (p^b) w j := by
  rw [pair_value hp (hb.trans hh) hh hx hc,pair_value hp (hb.trans hh) hh hw hd,
    pair_value hp (hb.trans hh) hh hx hc,pair_value hp (hb.trans hh) hh hw hd]
  apply pair_algebra
  apply power_equal hp hb
  rw [Nat.cast_add,Nat.cast_add]
  unfold diff at he
  linear_combination he

theorem quadratic (x s y t z w r u v a b c : R)
    (ha : (x+a*s)*(y+a*t)*u = z*(w+a*r)*v)
    (hb : (x+b*s)*(y+b*t)*u = z*(w+b*r)*v)
    (hc : (x+c*s)*(y+c*t)*u = z*(w+c*r)*v) :
    (a-b)*(a-c)*(b-c)*s*t*u = 0 := by
  linear_combination (b-c)*ha + (c-a)*hb + (a-b)*hc

theorem along_pair [NeZero Q] {T M : ℕ} (hd : T ∣ Q)
    (x : Plane Q) (L : Eight → Lattice) (i j : Four) (a : Fin M) :
    paired L T (x + slide Q (normal (L (i,false))) a) j =
      (read T (L (j,false)) x + (a.val:ZMod T) * ↑(det (L (j,false)) (L (i,false)))) *
      (read T (L (j,true)) x + (a.val:ZMod T) * ↑(det (L (j,true)) (L (i,false)))) := by
  rw [paired,along_det hd,along_det hd]

end Pythagorean.Spacing

