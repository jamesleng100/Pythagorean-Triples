import Pythagorean.FHAperiodic
import Pythagorean.FHPeriodicTest

/-!
# The converse to Theorem 2.5 and an interval version of the uniformity upgrade
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {q N s : ℕ} {f : ℕ → ℂ} {δ ε : ℝ}

theorem moment_down {G : Type} [AddCommGroup G] [Fintype G] {d : ℕ}
    (hd : 1 ≤ d) (he : 0 ≤ δ) {u : G → ℂ} (h : moment d u ≤ δ^(2^(d+1))) :
    moment 1 u ≤ δ^4 := by
  induction d, hd using Nat.le_induction with
  | base => exact h
  | succ d _ ih =>
    apply ih
    apply le_of_sq_le_sq _ (by positivity)
    refine (Scale.moment_next d u).trans (h.trans_eq ?_)
    rw [pow_succ (2:ℕ) (d+1),pow_mul]

theorem two_of_interval (hs : 2 ≤ s) (hn : 0 < N) (hd : 0 < δ)
    (hu : intervalNorm s N f ≤ δ) : moment 1 (cut N (2*N+1) f) ≤ δ^4 := by
  have h₀ := interval_mask (by omega : 0 < s) hn
  have h₁ : gowers s (cut N (2*N+1) (fun _ => 1)) ≤ 1 := by
    rw [gowers_le_iff _ _ zero_le_one,one_pow]
    exact Scale.moment_bound _ (cut_bound (fun _ _ => by simp))
  rw [intervalNorm,div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) h₀)] at hu
  have hv := hu.trans (mul_le_of_le_one_right hd.le h₁)
  rw [gowers_le_iff _ _ hd.le] at hv
  exact moment_down (d := s-1) (by omega) hd.le
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)])

theorem weighted_progression (hq : 0 < q) (b X : ℕ) (f : ℕ → ℂ) :
    ∃ w : ZMod q → ℂ, (∀ a, ‖w a‖ ≤ 1) ∧
      partialSum (fun n => f (q*n+b)) X =
        (∑ n ∈ Icc 1 (q*X+b), f n * w n) - ∑ n ∈ Icc 1 b, f n * w n := by
  let w (a : ZMod q) : ℂ := if a = (b:ZMod q) then 1 else 0
  refine ⟨w,fun a => by unfold w; split <;> simp,?_⟩
  have hw (n : ℕ) : f (b+n) * w (b+n : ℕ) =
      if q ∣ n then f (b+n) else 0 := by
    simp [w,ZMod.natCast_eq_zero_iff]
  have hi : Function.Injective (q * ·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hq he
  rw [Nat.add_comm (q*X),Sampling.blocks_add (fun n => f n * w n) b (q*X),
    add_sub_cancel_left]
  simp only [hw]
  rw [← sum_filter,divisor_set _ hq,sum_image hi.injOn,Nat.mul_div_cancel_left _ hq,
    partialSum]
  exact sum_congr rfl (fun n _ => by rw [Nat.add_comm b])

/-- The converse finite estimate holds without multiplicativity. -/
theorem small_progressions (hs : 2 ≤ s) (hq : 0 < q) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ N : ℕ, L ≤ N → ∀ f : ℕ → ℂ,
      (∀ n, 0 < n → ‖f n‖ ≤ 1) → intervalNorm s N f ≤ δ →
        ∀ b X : ℕ, q*X+b ≤ N → ‖partialSum (fun n => f (q*n+b)) X‖ ≤ ε*N := by
  obtain ⟨δ,hd,L,h⟩ := Fixed.two_periodic q (by positivity : 0 < ε/6)
  refine ⟨δ,hd,L+1,?_⟩
  intro N hn f hf hu b X hx
  have hh := h (2*N+1) (by omega) q hq le_rfl (cut N (2*N+1) f)
    (fun x => (cut_bound hf x).trans (by norm_num)) (two_of_interval hs (by omega) hd hu)
  obtain ⟨w,hw,ht⟩ := weighted_progression hq b X f
  have hr (Y : ℕ) (hy : Y ≤ N) :
      ‖∑ n ∈ Icc 1 Y, f n * w n‖ ≤ ε/6 * ((2*N+1:ℕ):ℝ) := by
    have hv : (∑ n ∈ Icc 1 Y, f n * w n) =
        ∑ n ∈ Icc 1 Y, cut N (2*N+1) f n * w n := by
      refine sum_congr rfl fun n ha => ?_
      obtain ⟨ha,hb⟩ := mem_Icc.mp ha
      rw [cut,place_cast (mem_Icc.mpr ⟨ha,by omega⟩),if_pos (hb.trans hy)]
    rw [hv]
    exact hh Y (by omega) w hw
  rw [ht]
  refine (norm_sub_le _ _).trans ((add_le_add (hr _ hx) (hr _ (by omega))).trans ?_)
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hn' he.le]

theorem aperiodic_of_uniform (hs : 2 ≤ s) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1)
    (h : Tendsto (fun N => intervalNorm s N f) atTop (𝓝 0)) : Aperiodic f := by
  intro q b hq _
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let C : ℝ := q + (b:ℝ)
  have hc : 0 < C := by unfold C; positivity
  let η := (ε/2)/C
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨δ,hd,L,ht⟩ := small_progressions hs hq hp
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hd))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop J,eventually_gt_atTop 0]
    with X hl hj hx
  have hy : X ≤ q*X+b := (Nat.le_mul_of_pos_left X hq).trans (Nat.le_add_right _ _)
  have hr : intervalNorm s (q*X+b) f < δ := hJ _ (hj.trans hy)
  have hu := ht _ (hl.trans hy) f hf hr.le b X le_rfl
  have hb : ((q*X+b:ℕ):ℝ) ≤ C*X := by
    unfold C
    rw [add_mul]
    exact_mod_cast (show q*X+b ≤ q*X+b*X from Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right b hx))
  rw [dist_zero_right,norm_div,Complex.norm_natCast,div_lt_iff₀ (Nat.cast_pos.mpr hx)]
  refine hu.trans_lt ((mul_le_mul_of_nonneg_left hb hp.le).trans_lt ?_)
  rw [← mul_assoc,show η*C = ε/2 from div_mul_cancel₀ _ hc.ne']
  exact mul_lt_mul_of_pos_right (half_lt_self he) (Nat.cast_pos.mpr hx)

theorem aperiodic_iff (hi : Scale.Inverse) (hs : 2 ≤ s) (hf : Multiplicative f) :
    Aperiodic f ↔ Tendsto (fun N => intervalNorm s N f) atTop (𝓝 0) :=
  ⟨theorem_2_5 hi hs hf,aperiodic_of_uniform hs hf.disk⟩

theorem aperiodic_iff_two (hf : Multiplicative f) :
    Aperiodic f ↔ Tendsto (fun N => intervalNorm 2 N f) atTop (𝓝 0) :=
  ⟨theorem_2_5_two hf,aperiodic_of_uniform le_rfl hf.disk⟩

/-- Uniform across all multiplicative functions on the same interval.
The hypothesis concerns an ordinary normalized U² interval norm. -/
theorem interval_upgrade (hi : Scale.Inverse) (hs : 2 ≤ s) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ N : ℕ, L ≤ N → ∀ f, Multiplicative f →
      intervalNorm 2 N f ≤ δ → intervalNorm s N f < ε := by
  obtain ⟨q,L,hq,_,η,hη,h⟩ := interval_inverse hi hs he
  obtain ⟨δ,hd,J,ht⟩ := small_progressions le_rfl hq hη
  refine ⟨δ,hd,max L J,?_⟩
  intro N hn f hf hu
  by_contra! hv
  obtain ⟨b,_,X,hx,hb⟩ := h N (max_le_iff.mp hn).1 f hf hv
  exact hb.not_ge (ht N (max_le_iff.mp hn).2 f hf.disk hu b X hx)

end Pythagorean.Cube.FH
