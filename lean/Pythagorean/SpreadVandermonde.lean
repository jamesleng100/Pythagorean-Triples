import Pythagorean.SpreadCross

/-!
# The nonzero integer forced to vanish at three distinct translates
-/

noncomputable section

namespace Pythagorean.Spacing

open Gaussian Principal Profiles Finset Pythagorean.Cube
open scoped Classical

variable {p Q J H b M : ℕ} {L : Eight → Lattice}
    {i j : Four} {a d e : Fin M}

def obstruction (L : Eight → Lattice) (c : Labels p J) (i j : Four) (a d e : Fin M) : ℤ :=
  ((a.val:ℤ)-d.val)*((a.val:ℤ)-e.val)*((d.val:ℤ)-e.val) *
    det (L (j,false)) (L (i,false)) * det (L (j,true)) (L (i,false)) *
      (p:ℤ)^valuation c i

theorem obstruction_ne (hL : Separate L) (hp : p.Prime) (c : Labels p J)
    (hij : i ≠ j) (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e) :
    obstruction L c i j a d e ≠ 0 := by
  have h₁ := hL (j,false) (i,false) (fun h => hij (congrArg Prod.fst h).symm)
  have h₂ := hL (j,true) (i,false) (fun h => hij (congrArg Prod.fst h).symm)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (apart had) (apart hae)) (apart hde)) h₁) h₂)
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))

variable [NeZero Q]

theorem three_cross {R : ℕ} (hd : R ∣ Q) (x w : Plane Q)
    (L : Eight → Lattice) (i j : Four) (a d e : Fin M)
    (h : ∀ t : Fin M, t = a ∨ t = d ∨ t = e →
      paired L R (x + slide Q (normal (L (i,false))) t) j * paired L R w i =
        paired L R (x + slide Q (normal (L (i,false))) t) i * paired L R w j) :
    ((a.val:ZMod R)-d.val)*((a.val:ZMod R)-e.val)*((d.val:ZMod R)-e.val) *
      ↑(det (L (j,false)) (L (i,false))) * ↑(det (L (j,true)) (L (i,false))) *
        paired L R w i = 0 := by
  have hz : det (L (i,false)) (L (i,false)) = 0 := by unfold det; ring
  simp only [along_pair hd,hz,Int.cast_zero,mul_zero,add_zero] at h
  exact quadratic _ _ _ _ _ _ _ _ _ _ _ _
    (h a (Or.inl rfl)) (h d (Or.inr (Or.inl rfl))) (h e (Or.inr (Or.inr rfl)))

def cell (L : Eight → Lattice) (H : ℕ) (c : Labels p J) (i j : Four) (r : ZMod (p^b))
    (Q : ℕ) : Set (Plane Q) :=
  {x | x ∈ safe L p J Q ∧ Fits L c x ∧ diff L p H b i j x = r}

theorem three_hits (hp : p.Prime) (hb : 2 ≤ b) (hh : b ≤ H) (hQ : p^b ∣ Q)
    (x : Plane Q) (c : Labels p J) (i j : Four) (r : ZMod (p^b)) (a d e : Fin M)
    (h : ∀ t : Fin M, t = a ∨ t = d ∨ t = e →
      x + slide Q (normal (L (i,false))) t ∈ cell L H c i j r Q) :
    (obstruction L c i j a d e : ZMod (p^b)) = 0 := by
  let w := x + slide Q (normal (L (i,false))) a
  have hw : w ∈ cell L H c i j r Q := h a (Or.inl rfl)
  have ht := three_cross hQ x w L i j a d e (fun t ht =>
    cross_product hp hb hh (h t ht).1 hw.1 (h t ht).2.1 hw.2.1
      ((h t ht).2.2.trans hw.2.2.symm))
  rw [pair_value hp (hb.trans hh) hh hw.1 hw.2.1,← mul_assoc] at ht
  apply (fixedUnit hh c i * generator hp b ^ pairedTime (times L p H w) i).isUnit.mul_right_cancel
  rw [zero_mul]
  simpa only [obstruction,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_pow] using ht

end Pythagorean.Spacing

