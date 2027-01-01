import Pythagorean.JointPairing

/-!
# Conditional cancellation against vectors fixed in a twist
-/

noncomputable section

namespace Pythagorean.Joint

open Filter Sieve Successive Spectrum Concentration
open scoped Topology InnerProductSpace

theorem absolute_average {I : Type} [Fintype I] (f : I → ℝ) :
    |avg f| ≤ avg fun i => |f i| := by
  rw [avg,avg,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

namespace Cut

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (R : Cut V) (S : Spectrum.Unitary V) (γ : D →* Circle)
  (u : Double V) (v : V) (i : Five) (x : Sample i)

def changed (a : Sample i) :=
  ‖(S.twist γ).T (s i x) u - (S.twist γ).T (s i (refresh i x a)) u‖

def variation (a : Sample i) := ⟪S.T (s i a) u.fst,R.op (residual S v i a)⟫_ℝ

theorem inside (w : Double V) :
    |avg (fun y => R.combine (γ (s i (refresh i x y))) w (residual S v i (refresh i x y)))| ≤
      (‖(noise γ false i x).apply S v‖ + ‖(noise γ true i x).apply S v‖) * ‖w‖ := by
  unfold combine
  rw [avg_add,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (R.one_component S γ v w.fst false i x).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le V w) (norm_nonneg _))
  exact (R.one_component S γ v w.snd true i x).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le V w) (norm_nonneg _))

theorem refresh_bound :
    |avg (fun y => R.variation S u v i (refresh i x y))| ≤
      (4*‖v‖) * avg (changed S γ u i x) +
      ‖u‖ * (‖(noise γ false i x).apply S v‖ + ‖(noise γ true i x).apply S v‖) := by
  let w := (S.twist γ).T (s i x) u
  let B := fun y => R.combine (γ (s i (refresh i x y))) w (residual S v i (refresh i x y))
  let A := fun y => R.variation S u v i (refresh i x y)
  have hh (y) : |A y - B y| ≤ 4*‖v‖ * changed S γ u i x y := by
    let a := refresh i x y
    refine (R.replace_twist S γ (s i a) u w (residual S v i a)).trans ?_
    refine (mul_le_mul_of_nonneg_left (residual_bound S v i a) (by positivity)).trans_eq ?_
    rw [norm_sub_rev,changed]
    unfold w a
    ring
  have he := abs_add_le (avg A - avg B) (avg B)
  rw [sub_add_cancel,← avg_sub] at he
  refine he.trans (add_le_add ?_ ?_)
  · exact ((absolute_average _).trans (avg_mono hh)).trans_eq (avg_mul _ _)
  have hi := R.inside S γ v i x w
  rw [show ‖w‖ = ‖u‖ from LinearIsometry.norm_map _ _,mul_comm] at hi
  exact hi

theorem fluctuation (hs : Cube.Structure) (hu : (S.twist γ).Fixed weights five legTwo u) :
    Tendsto (fun j => avg (R.variation S u v j)) five (𝓝 0) := by
  have ht := ((fixed_refresh hs hu).const_mul (4*‖v‖)).add
    (((noise_limit γ false hs S v).add (noise_limit γ true hs S v)).const_mul ‖u‖)
  rw [add_zero,mul_zero,mul_zero,add_zero] at ht
  refine squeeze_zero_norm (fun j => ?_) ht
  rw [Real.norm_eq_abs,← refresh_avg j (R.variation S u v j)]
  refine ((absolute_average _).trans (avg_mono (R.refresh_bound S γ u v j))).trans_eq ?_
  rw [avg_add,avg_mul,avg_mul,avg_add,
    avg_prod (I := Sample j) (J := Sample j)]
  rfl

end Cut

end Pythagorean.Joint

