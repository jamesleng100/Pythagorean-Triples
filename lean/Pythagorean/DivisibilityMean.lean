import Pythagorean.IntervalMean

/-!
# Asymptotic orthogonality of divisibility indicators
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Filter Concentration
open scoped Topology

theorem one_limit : Tendsto (fun X => mean X (fun _ => 1)) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have hv := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with X hx
    change 1 - 1/X ≤ _
    rw [mean_const,mul_one]
    field_simp
    linarith [Nat.lt_floor_add_one X]
  filter_upwards [eventually_gt_atTop 0] with X hx
  exact (mean_bounds hx (fun _ => ⟨zero_le_one,le_rfl⟩)).2

theorem multiple_limit {p : ℕ} (hp : 0 < p) :
    Tendsto (fun X => mean X (fun n => flag (p ∣ n))) atTop (𝓝 (1/(p:ℝ))) := by
  have hdiv : Tendsto (fun X : ℝ => X/p) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (a*p)] with X hx
    exact (le_div_iff₀ (by positivity : 0 < (p:ℝ))).mpr hx
  have hh := (one_limit.comp hdiv).const_mul (1/(p:ℝ))
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hx
  simpa only [Function.comp_apply,id,mul_one] using (mean_multiple hx hp (fun _ => 1)).symm

theorem pair_limit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Tendsto (fun X => mean X (fun n => flag (p ∣ n) * flag (q ∣ n))) atTop
      (𝓝 (if p = q then 1/(p:ℝ) else 1/(p:ℝ) * (1/(q:ℝ)))) := by
  by_cases he : p = q
  · subst q
    simp only [flag_mul,and_self,if_true]
    exact multiple_limit hp.pos
  have hc := Nat.coprime_primes hp hq |>.mpr he
  have hh (n : ℕ) : flag (p ∣ n) * flag (q ∣ n) = flag (p*q ∣ n) := by
    rw [flag_mul]
    have he : (p ∣ n ∧ q ∣ n) ↔ p*q ∣ n :=
      ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
        fun h => ⟨(dvd_mul_right p q).trans h,(dvd_mul_left q p).trans h⟩⟩
    rw [he]
  simp only [hh,if_neg he]
  simpa only [Nat.cast_mul,div_mul_div_comm,one_mul] using multiple_limit (mul_pos hp.pos hq.pos)

def centered (p n : ℕ) := flag (p ∣ n) - 1/(p:ℝ)

def variance (p : ℕ) := 1/(p:ℝ) - 1/(p:ℝ) * (1/(p:ℝ))

theorem centered_limit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Tendsto (fun X => mean X (fun n => centered p n * centered q n)) atTop
      (𝓝 (if p = q then variance p else 0)) := by
  let a := 1/(p:ℝ)
  let b := 1/(q:ℝ)
  have hh := (((pair_limit hp hq).sub ((multiple_limit hp.pos).const_mul b)).sub
    ((multiple_limit hq.pos).const_mul a)).add (one_limit.const_mul (a*b))
  have he (X : ℝ) : mean X (fun n => centered p n * centered q n) =
      mean X (fun n => flag (p ∣ n) * flag (q ∣ n)) -
      b * mean X (fun n => flag (p ∣ n)) - a * mean X (fun n => flag (q ∣ n)) +
      (a*b) * mean X (fun _ => 1) := by
    rw [← mean_mul,← mean_mul,← mean_mul,← mean_sub,← mean_sub,← mean_add]
    congr 1
    funext n
    unfold centered a b
    ring
  simp only [he]
  convert hh using 2
  unfold variance a b
  split <;> first | subst q; ring | ring

end Pythagorean.PrimeScale

