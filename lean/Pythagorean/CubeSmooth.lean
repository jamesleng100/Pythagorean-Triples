import Pythagorean.CubeKernel

/-!
# A single family of interval tests controls the whole structured part
-/

noncomputable section

namespace Pythagorean.Cube

open Finset

variable {M Q N b : ℕ} {R α : ℝ} {K : ZMod M → ℂ}

def smooth (N : ℕ) (K : ZMod M → ℂ) (f : ℕ → ℂ) (x : ZMod M) :=
  (∑ n ∈ Icc 1 N, f n * K (x-n)) / (M:ℂ)

namespace Kernel

theorem sum_chunk (h : Kernel Q R K) (hQ : 0 < Q) (hr : 0 ≤ R)
    (hb : 0 < b) (hN : N < M) (x : ZMod M) (r : Cells Q b)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ chunk N Q b r, f n * K (x-n)‖ ≤
      R * ‖∑ n ∈ chunk N Q b r, f n‖ + (chunk N Q b r).card * (R/b) := by
  obtain ⟨z,hz,he⟩ := h.representative hQ hr hb hN x r
  let s := chunk N Q b r
  have hh : (∑ n ∈ s, f n * K (x-n)) =
      z * (∑ n ∈ s, f n) + ∑ n ∈ s, f n * (K (x-n) - z) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => R/b) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul])
  intro n hn
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf n)).trans (he n hn)

theorem safe (h : Kernel Q R K) (hQ : 0 < Q) (hr : 0 ≤ R)
    (hb : 0 < b) (hN : N < M) (x : ZMod M)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hs : ∀ r, ‖∑ n ∈ chunk N Q b r, f n‖ ≤ α*M) :
    ‖∑ n ∈ Icc 1 N, f n * K (x-n)‖ ≤
      Fintype.card (Cells Q b) * (R*(α*M)) + (N:ℝ)*(R/b) := by
  have he (g : ℕ → ℂ) : (∑ n ∈ Icc 1 N, g n) = ∑ r, ∑ n ∈ chunk N Q b r, g n := by
    rw [← sum_biUnion (chunks_disjoint _ _ _),chunks_cover hQ]
  have hc : ∑ r, (chunk N Q b r).card = N := by
    rw [← card_biUnion (chunks_disjoint _ _ _),chunks_cover hQ,Nat.card_Icc,Nat.add_sub_cancel]
  rw [he (fun n => f n * K (x-n))]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun r _ =>
    (h.sum_chunk hQ hr hb hN x r f hf).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hs r) hr) le_rfl))).trans_eq ?_)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,← Nat.cast_sum,hc]

theorem smooth_bound (h : Kernel Q R K) (hQ : 0 < Q) (hr : 0 ≤ R)
    (hb : 0 < b) (hN : N < M) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hs : ∀ r, ‖∑ n ∈ chunk N Q b r, f n‖ ≤ α*M) (x : ZMod M) :
    ‖smooth N K f x‖ ≤ Fintype.card (Cells Q b) * R * α + R/b := by
  have hp : 0 < M := Nat.zero_lt_of_lt hN
  rw [smooth,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < M)]
  refine (h.safe hQ hr hb hN x f hf hs).trans ?_
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN.le) (by positivity : 0 ≤ R/(b:ℝ))
  linarith only [hh]

end Kernel

end Pythagorean.Cube

