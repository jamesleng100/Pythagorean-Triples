import Pythagorean.SpreadSafe
import Pythagorean.UnitSections
import Pythagorean.PrincipalCyclicRow

/-!
# Bounded labels for the unit representatives and valuations

The label type does not depend on the precision of the unit characters.
-/

noncomputable section

namespace Pythagorean.Spacing

open Gaussian Principal Profiles Finset Pythagorean.Cube
open scoped Classical

variable {p Q J H b : ℕ} {L : Eight → Lattice}

abbrev Labels (p J : ℕ) := Eight → Fin J × (ZMod (p^2))ˣ

def Fits (L : Eight → Lattice) (c : Labels p J) (x : Plane Q) :=
  ∀ i, (project Q (L i) x).val.factorization p = (c i).1.val ∧
    localUnit p 2 (project Q (L i) x).val = (c i).2

theorem has_label (hp : p.Prime) {x : Plane Q} (hx : x ∈ safe L p J Q) :
    ∃ c : Labels p J, Fits L c x := by
  let n := fun i => (project Q (L i) x).val
  exact ⟨fun i => (⟨(n i).factorization p,shallow hp (safe_pos hx i) (hx i)⟩,
    localUnit p 2 (n i)),fun _ => ⟨rfl,rfl⟩⟩

def core (hb : b ≤ H) (c : Labels p J) (i : Eight) : (ZMod (p^b))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p hb) (sectionAt p H (c i).2)

def times (L : Eight → Lattice) (p H : ℕ) (x : Plane Q) (i : Eight) :=
  clock p H (project Q (L i) x).val

def paired (L : Eight → Lattice) (R : ℕ) (x : Plane Q) (i : Four) :=
  read R (L (i,false)) x * read R (L (i,true)) x

def valuation (c : Labels p J) (i : Four) := (c (i,false)).1.val + (c (i,true)).1.val

def fixedUnit (hb : b ≤ H) (c : Labels p J) (i : Four) :=
  core hb c (i,false) * core hb c (i,true)

variable {x : Plane Q} {c : Labels p J}

theorem one_line (hp : p.Prime) (hh : 2 ≤ H) (hb : b ≤ H)
    (hx : x ∈ safe L p J Q) (hc : Fits L c x) (i : Eight) :
    read (p^b) (L i) x = (p:ZMod (p^b))^(c i).1.val *
      ↑(core hb c i * generator hp b ^ times L p H x i) := by
  have hn := safe_pos hx i
  have he := congrArg (ZMod.unitsMap (pow_dvd_pow p hb)) (section_product hp hh hn)
  rw [localUnit_cast hp hn hb,map_mul,map_pow,reduce_generator hp hb,(hc i).2] at he
  have hu := (localUnit_project (H := b) hp hn).symm
  rw [(hc i).1,he] at hu
  exact hu

theorem pair_value (hp : p.Prime) (hh : 2 ≤ H) (hb : b ≤ H)
    (hx : x ∈ safe L p J Q) (hc : Fits L c x) (i : Four) :
    paired L (p^b) x i = (p:ZMod (p^b))^valuation c i *
      ↑(fixedUnit hb c i * generator hp b ^ pairedTime (times L p H x) i) := by
  rw [paired,one_line hp hh hb hx hc,one_line hp hh hb hx hc,valuation,pairedTime,
    fixedUnit,pow_add,pow_add]
  simp only [Units.val_mul]
  ac_rfl

theorem power_equal (hp : p.Prime) (hb : 2 ≤ b) {m n : ℕ}
    (he : (m:ZMod (p^b)) = n) :
    generator hp b ^ m = generator hp b ^ n := by
  have hd : orderOf (generator hp b) ∣ p^b := by
    rw [generator_order hp hb]
    exact pow_dvd_pow _ (Nat.sub_le _ _)
  have hx := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).of_dvd hd
  rw [← pow_mod_orderOf _ m,← pow_mod_orderOf _ n,show m % orderOf (generator hp b) =
    n % orderOf (generator hp b) from hx]

end Pythagorean.Spacing

