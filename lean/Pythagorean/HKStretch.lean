import Pythagorean.HKAutomorphism

/-!
# Fixed positive dilations on the limiting prime cycles
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

def stretch (a : ℕ) (p : S.Ph) : S.Ph := fun i x => p i (a*x)

variable {a d : ℕ} {p : S.Ph}

theorem stretch_zero (p : S.Ph) : stretch 0 p = fun i _ => p i 0 := by
  funext i x
  simp [stretch]

theorem stretch_mul (p : S.Ph) (a b : ℕ) : stretch (a*b) p = stretch b (stretch a p) := by
  funext i x
  simp only [stretch,Nat.cast_mul,mul_assoc]

theorem lower_iff_stretch (ha : 0 < a) : Lower d (stretch a p) ↔ Lower d p := by
  classical
  have he : ∀ᶠ i in S.U, (a:S.G i) ≠ 0 := by
    filter_upwards [S.grows.eventually (eventually_gt_atTop a)] with i hi
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hi.not_ge (Nat.le_of_dvd ha h)
  let e : S.Sym := fun i =>
    if h : (a:S.G i) ≠ 0 then
      { toEquiv := Equiv.mulLeft₀ (a:S.G i) h
        map_add' := fun x y => mul_add _ _ _ }
    else AddEquiv.refl _
  have hh : ∀ᶠ i in S.U, stretch a p i = pull e p i := by
    filter_upwards [he] with i hi
    unfold pull e
    rw [dif_pos hi]
    rfl
  exact (lower_iff_equal hh).trans (lower_iff_pull e)

theorem Lower.stretch (hp : Lower d p) (a : ℕ) : Lower d (stretch a p) := by
  rcases Nat.eq_zero_or_pos a with rfl|h
  · rw [stretch_zero]
    exact Lower.constant _
  exact (lower_iff_stretch h).mpr hp

theorem Character.dilate (hp : Character d p) (a : ℕ) : Character d (stretch a p) := by
  intro t
  have he : delta t (stretch a p) = stretch a (delta (fun i => (a : S.G i) * t i) p) := by
    funext i x
    simp only [stretch,delta,mul_add]
  rw [he]
  exact (hp _).stretch _

end Pythagorean.Cube.Scale

