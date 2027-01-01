import Pythagorean.PrincipalSamples
import Pythagorean.CubeAverage

/-!
# Bounding a fibre by the number of hits along a short list of translates
-/

noncomputable section

namespace Pythagorean.Spacing

open Finset Principal Concentration Pythagorean.Cube
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] {M : ℕ} {ε : ℝ}

theorem translate_count [AddCommGroup X] [Nonempty I] (S : Set X) (v : I → X) (d : ℕ)
    (h : ∀ x, (univ.filter (fun t => x + v t ∈ S)).card ≤ d) :
    empirical (@id X) S ≤ d/(Fintype.card I:ℝ) := by
  have he (i : I) : avg (fun x => flag (x+v i ∈ S)) = empirical (@id X) S :=
    shift (fun x => flag (x ∈ S)) _
  have hh (x : X) : avg (fun i => flag (x + v i ∈ S)) ≤ d/(Fintype.card I:ℝ) := by
    rw [avg_flag]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (h x)) (Nat.cast_nonneg _)
  have ht := avg_le hh
  rw [swap] at ht
  simp only [he] at ht
  rwa [avg_const] at ht

theorem count_one [AddCommGroup X] [Nonempty I] (S : Set X) (v : I → X)
    (h : ∀ x a b, x + v a ∈ S → x + v b ∈ S → a = b) :
    empirical (@id X) S ≤ 1/(Fintype.card I:ℝ) := by
  simpa only [Nat.cast_one] using translate_count S v 1 (fun x =>
    card_le_one.mpr fun a ha b hb => h x a b (mem_filter.mp ha).2 (mem_filter.mp hb).2)

theorem count_two [AddCommGroup X] [Nonempty I] (S : Set X) (v : I → X)
    (h : ∀ x a b c, a ≠ b → a ≠ c → b ≠ c →
      x + v a ∈ S → x + v b ∈ S → x + v c ∈ S → False) :
    empirical (@id X) S ≤ 2/(Fintype.card I:ℝ) := by
  suffices he : empirical (@id X) S ≤ (↑(2:ℕ):ℝ)/(Fintype.card I:ℝ) by
    simpa only [Nat.cast_ofNat] using he
  apply translate_count S v 2
  intro x
  by_contra! ht
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp ht
  exact h x a b c hab hac hbc (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2

theorem small_ratio (n : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ n/(M:ℝ) < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (n/ε)
  refine ⟨m+1,Nat.succ_pos _,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ he).mp (hm.trans (Nat.cast_lt.mpr (Nat.lt_succ_self _)))

theorem cover_bound (μ : Mass X) (S : Set X) (f : I → Set X)
    (hs : ∀ x ∈ S, ∃ i, x ∈ f i) (h : ∀ i, μ (f i) ≤ ε) :
    μ S ≤ Fintype.card I * ε := by
  have hc : S ⊆ ⋃ i ∈ univ, f i := by
    intro x hx
    obtain ⟨i,hi⟩ := hs x hx
    exact Set.mem_iUnion₂.mpr ⟨i,mem_univ _,hi⟩
  refine ((μ.mono hc).trans (μ.cover univ f)).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

end Pythagorean.Spacing

