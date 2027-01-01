import Pythagorean.AdditiveInput

/-!
# A bounded primitive of a bounded real cocycle

After each doubling the error in the cocycle equation is halved.
An ultralimit makes the equation exact, without a choice of normalizations.
-/

noncomputable section

namespace Pythagorean.Deviations

open Filter Set
open scoped Topology

variable {v : D → D → ℝ} {C : ℝ}

structure Law (v : D → D → ℝ) : Prop where
  symmetric : ∀ x y, v x y = v y x
  assoc : ∀ x y z, v x y + v (x*y) z = v x (y*z) + v y z

theorem doubling (h : Law v) (x y : D) :
    v (x*y) (x*y) - v x x - v y y = v (x*x) (y*y) - 2*v x y := by
  have h₁ := h.assoc x y (x*y)
  have h₂ := h.assoc x x (y*y)
  have h₄ := h.assoc x y y
  rw [show y*(x*y) = x*(y*y) by ac_rfl,h.symmetric y (x*y)] at h₁
  linarith only [h₁,h₂,h₄]

def iterate (v : D → D → ℝ) : ℕ → D → ℝ
  | 0, _ => 0
  | n+1, x => (iterate v n (x*x) - v x x)/2

theorem iterate_bound (hc : 0 ≤ C) (h : ∀ x y, |v x y| ≤ C) (n : ℕ) (x : D) :
    |iterate v n x| ≤ C := by
  induction n generalizing x with
  | zero => simpa [iterate] using hc
  | succ n ih =>
    rw [iterate,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
    exact (abs_sub _ _).trans ((add_le_add (ih _) (h _ _)).trans_eq (by ring))

theorem iterate_error (hv : Law v) (h : ∀ x y, |v x y| ≤ C) (n : ℕ) (x y : D) :
    |iterate v n (x*y) - iterate v n x - iterate v n y - v x y| ≤ C/2^n := by
  induction n generalizing x y with
  | zero => simpa [iterate] using h x y
  | succ n ih =>
    have he : iterate v (n+1) (x*y) - iterate v (n+1) x - iterate v (n+1) y - v x y =
        (iterate v n (x*x*(y*y)) - iterate v n (x*x) - iterate v n (y*y) -
          v (x*x) (y*y))/2 := by
      simp only [iterate,show x*y*(x*y) = x*x*(y*y) by ac_rfl]
      linarith only [doubling hv x y]
    rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),pow_succ,← div_div]
    exact div_le_div_of_nonneg_right (ih _ _) (by norm_num)

theorem bounded_primitive (hv : Law v) (hc : 0 ≤ C) (h : ∀ x y, |v x y| ≤ C) :
    ∃ w : D → ℝ, (∀ x, |w x| ≤ C) ∧ ∀ x y, w (x*y) - w x - w y = v x y := by
  let P := Ultrafilter.of (atTop : Filter ℕ)
  let a := fun x n => iterate v n x
  have hl (x) : ∃ t ∈ Icc (-C) C, Tendsto (a x) P (𝓝 t) :=
    isCompact_Icc.ultrafilter_le_nhds (P.map (a x)) (le_principal_iff.mpr
      (show ∀ᶠ n in (P : Filter ℕ), a x n ∈ Icc (-C) C from
        Eventually.of_forall fun n => abs_le.mp (iterate_bound hc h n x)))
  choose w hw ht using hl
  refine ⟨w,fun x => abs_le.mpr (hw x),fun x y => ?_⟩
  have he : Tendsto (fun n : ℕ => C/2^n) P (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).mono_left
      (Ultrafilter.of_le _)
  have hz := le_of_tendsto_of_tendsto'
    ((((ht (x*y)).sub (ht x)).sub (ht y)).sub_const (v x y)).abs he
    (fun n => iterate_error hv h n x y)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

end Pythagorean.Deviations

