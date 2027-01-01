import Pythagorean.SpreadRead

/-!
# Discarding cells with a deep valuation on any one form
-/

noncomputable section

namespace Pythagorean.Spacing

open Gaussian Principal Finset Pythagorean.Cube
open scoped Classical

variable {p Q M J : ℕ} {L : Eight → Lattice} {δ : ℝ}

def safe (L : Eight → Lattice) (p J Q : ℕ) : Set (Plane Q) :=
  {x | ∀ i, ¬p^J ∣ (project Q (L i) x).val}

theorem safe_pos {x : Plane Q} (hx : x ∈ safe L p J Q) (i : Eight) :
    0 < (project Q (L i) x).val :=
  Nat.pos_of_ne_zero (fun h => hx i (by rw [h]; exact dvd_zero _))

theorem safe_cutoff (hL : Separate L) (hp : p.Prime) (hd : 0 < δ) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ Q : ℕ, ∀ [NeZero Q], p^J ∣ Q →
      empirical (@id (Plane Q)) (safe L p J Q)ᶜ ≤ δ/16 := by
  obtain ⟨M,hM,hm⟩ := small_ratio (Fintype.card Eight) (by positivity : 0 < δ/16)
  letI : NeZero M := ⟨hM.ne'⟩
  let d := fun y : Eight × Fin M × Fin M =>
    ((y.2.1.val:ℤ) - y.2.2.val) * det (L y.1) (L (other y.1))
  obtain ⟨J,hJ,hj⟩ := finite_precision hp d
  refine ⟨J,hJ,?_⟩
  intro Q inst hQ
  let E := fun i : Eight => {x : Plane Q | read (p^J) (L i) x = 0}
  have hc (x : Plane Q) (hx : x ∈ (safe L p J Q)ᶜ) : ∃ i, x ∈ E i := by
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact ⟨i,(ZMod.natCast_eq_zero_iff _ _).mpr (Classical.byContradiction hi)⟩
  have he (i : Eight) : empirical (@id (Plane Q)) (E i) ≤ 1/(Fintype.card (Fin M):ℝ) := by
    apply count_one (E i) (slide Q (normal (L (other i))))
    intro x a b ha hb
    have hh : read (p^J) (L i) (x + slide Q (normal (L (other i))) a) =
        read (p^J) (L i) (x + slide Q (normal (L (other i))) b) :=
      Eq.trans ha (Eq.symm hb)
    rw [along_det hQ,along_det hQ,add_right_inj] at hh
    by_contra hab
    refine hj (i,a,b) (mul_ne_zero (apart hab) (det_ne hL i)) ?_
    simp only [d,Int.cast_mul,Int.cast_sub,Int.cast_natCast,sub_mul,hh,sub_self]
  refine (cover_bound _ _ _ hc he).trans ?_
  rw [Fintype.card_fin,← mul_div_assoc,mul_one]
  exact hm.le

end Pythagorean.Spacing

