import Pythagorean.MakeFrame
import Pythagorean.DetectDifferential
import Pythagorean.FiniteDelay

/-!
# Frobenius slopes as inclusions of fields

For multiples prime to p we first adjoin the p-th powers. This gives
the whole field by the differential criterion. Iterate until the p-th
powers have become redundant, using finiteness of the original tuple.
-/

noncomputable section

namespace Pythagorean.Faces.AxisSystem

open Set

variable {E : Type} [Field E] [IsAlgClosed E] {k : Subfield E} [IsAlgClosed k]
    {p C : ℕ} [Fact p.Prime] [CharP E p] (d : AxisSystem k p C)
    {u : Axis} {n m M : ℕ}

theorem prime_decrease (hu : u ≠ 0) :
    d.P (p • u) ≤ powered p 1 (d.P u) := by
  intro x hx
  have ha := d.P_multiple hu (NeZero.pos p) hx
  exact diff_criterion (powered_le _) le_rfl ha fun _ hf _ => d.kill_prime hu hf _ hx

theorem unit_equality (hu : u ≠ 0) (hn : 0 < n) (hp : ¬ p ∣ n)
    (hr : (geom k).eRk (d.Z u) ≤ (geom k).eRk (d.Z (n • u))) :
    d.P (n • u) = d.P u := by
  have hj := d.P_multiple hu hn
  have ht : d.P u ≤ hull (d.P (n • u)) (powered p 1 (d.P u) : Set E) := by
    intro x hx
    refine diff_criterion (hull_le hj (fun _ h => powered_le 1 h))
      (show powered p 1 (d.P u) ≤ _ from fun _ h => subset_hull h) hx ?_
    exact fun _ hf hz => d.restrict_unit hu hn hp hf (hz.mono base_le_hull) x hx
  have hs : d.Z (n • u) ⊆ acl k (d.Z u) :=
    fun _ h => closureOver_mem.mp (d.A_multiple _ _ (closure_subset h))
  have hr' := reverse_span (d.finite _) hs hr
  have he : d.Z u ⊆ constants (d.P (n • u)) := fun _ hx =>
    (d.P_pure _).constants_le (closureOver_mem.mpr (hr' hx))
  obtain ⟨j,hj'⟩ := eventual_inclusion p (d.finite u) (d.base_P _) he
  have hv : powered p j (d.P u) ≤ d.P (n • u) :=
    ((powered_mono (d.P_B u)).trans hj').trans_eq (d.P_closed _)
  exact le_antisymm hj ((no_last_power ht j).trans (hull_le le_rfl fun _ h => hv h))

theorem multiple_ne (hu : u ≠ 0) (hn : 0 < n) : n • u ≠ 0 := by
  obtain ⟨_,h⟩ := (generic_pair hu).exists
  exact (h.mul_left hn).left

theorem power_decrease (hu : u ≠ 0) (j : ℕ) : d.P ((p^j) • u) ≤ powered p j (d.P u) := by
  induction j with
  | zero => rw [pow_zero,one_smul,powered_zero]
  | succ j ih =>
    rw [pow_succ',mul_smul,Nat.succ_eq_add_one,add_comm j,powered_add]
    exact (d.prime_decrease (multiple_ne hu (pow_pos (NeZero.pos p) j))).trans (powered_mono ih)

theorem valuation_bound (hu : u ≠ 0) (hn : 0 < n) (hp : ¬ p ∣ n)
    (hm : 0 < m) (hM : p^M ∣ m)
    (hr : (geom k).eRk (d.Z u) ≤ (geom k).eRk (d.Z (n • u))) :
    powered p (C+C) (d.B (m • u)) ≤ powered p M (d.B (n • u)) := by
  obtain ⟨j,rfl⟩ := hM
  have hj : 0 < j := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hm; omega)
  have h₁ := (d.P_multiple hu hj).trans_eq (d.unit_equality hu hn hp hr).symm
  rw [mul_smul]
  exact (d.lower_P _).trans ((d.power_decrease (multiple_ne hu hj) M).trans
    (powered_mono (h₁.trans (d.P_B _))))

end Pythagorean.Faces.AxisSystem

