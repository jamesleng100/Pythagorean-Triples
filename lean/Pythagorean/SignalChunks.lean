import Pythagorean.SignalCentered
import Pythagorean.CubeCentered

/-!
# The centered tests are small uniformly in the truncation point
-/

noncomputable section

namespace Pythagorean.Signal

open Filter Finset Pythagorean.Cube

variable {ι : Type} {d : PrimeScale.Data ι Circle} {c : ℂ}

theorem Flat.chunks (h : Flat d c) (Q b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (d.P : Filter ι), ∀ N ≤ ⌊d.N i⌋₊, ∀ r : Cells Q b,
      ‖∑ n ∈ chunk N Q b r, center (d.η i) c n‖ < ε*d.N i := by
  filter_upwards [eventually_all.mpr (fun a => h.prefix Q a he)] with i hi
  intro N hN r
  let v := centeredClass (d.η i) c Q r.1
  have hv (m : ℕ) (hm : m ≤ N) :
      ‖partialSum (fun n => if n%Q = r.1.val then center (d.η i) c n else 0) m‖ <
        ε*d.N i / 2 := by
    have hx : (fun n => if n%Q = r.1.val then center (d.η i) c n else 0) =
        fun n => v n / 2 := by
      funext n
      by_cases heq : n%Q = r.1.val <;> simp [v,centeredClass,center,byResidue,heq]
    rw [hx,partialSum,← sum_div,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact div_lt_div_of_pos_right (hi r.1 m (hm.trans hN)) (by norm_num)
  obtain ⟨m,l,hm,hl,hh⟩ := chunk_sum (N := N) r (center (d.η i) c)
  rw [hh]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add (hv m hm) (hv l hl)).trans_eq (add_halves _))

end Pythagorean.Signal

