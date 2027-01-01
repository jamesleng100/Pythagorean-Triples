import Pythagorean.FHResidueShift
import Pythagorean.FHSummation

/-!
# Transfer of cancellation and slow variation to the common interval
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

variable {p q r t N M D : ℕ} {v u : ℕ → ℂ} {A A' η : ℝ}

theorem scaled_slow (hs : Slow N q A v) (hr : 0 < r) (hn : D*r ≤ N) :
    Slow D q A (fun d => v (r*d)) := by
  intro d
  have ht := difference_many hs (r*d) r
  rw [mul_comm q r,← Nat.mul_add] at ht
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : (↑(D*r:ℕ):ℝ) ≤ N)
    (norm_nonneg (v (r*(d+q))-v (r*d)))
  rw [Nat.cast_mul,← mul_assoc] at hu
  exact le_of_mul_le_mul_right ((hu.trans ht).trans_eq (mul_comm _ _)) (Nat.cast_pos.mpr hr)

theorem sample_cancel (hp : 0 < p) (hd : q ∣ p) (ha : 0 ≤ A) (he : 0 ≤ η)
    (hs : Slow N p A v) (hu : ∀ n, ‖v n‖ ≤ 2) (hc : Cancels N q η v)
    (hr : 0 < r) (hcop : r.Coprime p) (hD : 0 < D) (h₁ : D*r ≤ N) (h₂ : N < (D+1)*r)
    (hl : 2*A + 8*p ≤ η*D) :
    Cancels D q (3*η) (fun d => v (r*d)) := by
  intro X hx w hw
  let y := ZMod.unitOfCoprime r (Nat.Coprime.of_dvd_right hd hcop)
  let W (x : ZMod q) := w ((↑(y⁻¹) : ZMod q) * x)
  have hW (x) : W (r*x) = w x := by
    change w ((↑(y⁻¹) : ZMod q) * (↑y * x)) = w x
    rw [← mul_assoc,Units.inv_mul,one_mul]
  let S := ∑ d ∈ Icc 1 X, v (r*d) * w d
  let T (t : ℕ) := ∑ d ∈ Icc 1 X, v (r*(d-1)+t) * W (↑(r*(d-1)+t:ℕ))
  have hn := (Nat.mul_pos hD hr).trans_le h₁
  have hm := (Nat.mul_le_mul_right r hx).trans h₁
  have hb : ‖∑ t ∈ Icc 1 r, T t‖ ≤ η * N := by
    have h := hc (r*X) ((mul_comm r X).le.trans hm) W (fun _ => hw _)
    rw [sum_blocks (fun n => v n * W n)] at h
    exact h
  have hu' : ‖(∑ t ∈ Icc 1 r, S) - ∑ t ∈ Icc 1 r, T t‖ ≤ r*(η*D) := by
    rw [norm_sub_rev,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (s := Icc 1 r) fun t ht =>
      (row_shift hp hn ha hs hu hd hcop (mem_Icc.mp ht).2 hm hw hW).trans hl).trans_eq ?_)
    simp [Nat.card_Icc,nsmul_eq_mul]
  have hv := (norm_le_norm_sub_add (∑ t ∈ Icc 1 r, S) (∑ t ∈ Icc 1 r, T t)).trans
    (add_le_add hu' hb)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hv
  have hn' : (N:ℝ) ≤ 2*D*r := by
    exact_mod_cast h₂.le.trans (Nat.mul_le_mul_right r (by omega : D+1 ≤ 2*D))
  change ‖S‖ ≤ _
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
  linarith only [hv,mul_le_mul_of_nonneg_left hn' he]

theorem dilated_test (hp : 0 < p) (hq : 0 < q) (hd : q ∣ p) (ha : 0 ≤ A) (ha' : 0 ≤ A')
    (he : 0 ≤ η) (hs : Slow N p A v) (hu : ∀ n, ‖v n‖ ≤ 2) (hc : Cancels N q η v)
    (hs' : Slow M q A' u) (hu' : ∀ n, ‖u n‖ ≤ 2)
    (hr : 0 < r) (hcop : r.Coprime p) (hD : 0 < D) (h₁ : D*r ≤ N) (h₂ : N < (D+1)*r)
    (ht : 0 < t) (hm : D*t ≤ M) (hl : 2*A + 8*p ≤ η*D) :
    ‖Sampling.inner D (fun d => v (r*d)) (fun d => u (t*d))‖ ≤ 2*(3*η)*(2*q+A') :=
  slow_test hD hq ha' (fun _ => hu' _) (scaled_slow hs' ht hm) (by positivity)
    (sample_cancel hp hd ha he hs hu hc hr hcop hD h₁ h₂ hl)

theorem inner_symm (D : ℕ) (v u : ℕ → ℂ) :
    ‖Sampling.inner D v u‖ = ‖Sampling.inner D u v‖ := by
  rw [← Complex.norm_conj (Sampling.inner D u v)]
  simp only [Sampling.inner,part,map_div₀,map_natCast,map_sum,map_mul,starRingEnd_self_apply]
  simp only [mul_comm]

end Fixed

end Pythagorean.Cube.FH
