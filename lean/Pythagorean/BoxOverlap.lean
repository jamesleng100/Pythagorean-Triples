import Pythagorean.OverlapEstimate

/-!
# Two congruent primes with a dense overlap in a coordinate box
-/

noncomputable section

namespace Pythagorean.Faces.SieveBox

open Filter Finset
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I]
    {A : Set (Sample I)} {s : Finset ℕ} {i : I} {C : ℕ}

theorem small (hs : ∀ q ∈ s, Nat.Prime q) (hm : 0 < mass s)
    (hc : Thin C (collisions i A s)) :
    ∀ᶠ N : ℕ in atTop, size C N A / total I N ≤ (4*bound I C + 2) / mass s := by
  unfold Thin at hc
  have ht : Tendsto (fun n => (s.card:ℝ) * (size C n (collisions i A s) / total I n))
      atTop (𝓝 0) := by
    simpa only [size,mul_zero] using hc.const_mul (s.card:ℝ)
  filter_upwards [upper i A C hs hm,ht.eventually (gt_mem_nhds one_pos)] with N hn hN
  have hv := total_pos I N
  change (s.card:ℝ) * (size C N (collisions i A s) / total I N) < 1 at hN
  rw [← mul_div_assoc,div_lt_one hv] at hN
  rw [div_le_div_iff₀ hv hm]
  apply le_of_mul_le_mul_left _ hm
  linarith only [hn,mul_lt_mul_of_pos_left hN hm]

theorem overlap (i : I) {p : ℕ} (hp : p.Prime) (m : ℕ) (ha : ¬ Thin C A) :
    ∃ l n : ℕ, 0 < l ∧ l < n ∧ ¬ p ∣ n ∧ l ≡ n [MOD p^m] ∧
      ¬ Thin C (overlaps i A l n) := by
  by_contra h
  apply ha
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards with N
    exact hb.trans_le (div_nonneg (sum_nonneg fun _ _ => (Concentration.flag_bounds _).1)
      (total_pos _ _).le)
  intro ε hε
  obtain ⟨s,hs,hp',hh⟩ := many_congruent hp m ((4*bound I C + 2) / ε)
  have hm : 0 < mass s := lt_trans (by unfold bound; positivity) hs
  have hc : Thin C (collisions i A s) := by
    apply collisions_thin
    intro l hl n hn hlt
    by_contra ht
    exact h ⟨l,n,(hp' _ hl).1.pos,hlt,(hp' _ hn).2,hh _ hl _ hn,ht⟩
  have hv : (4*bound I C + 2) / mass s < ε := by
    rw [div_lt_iff₀ hm,mul_comm ε]
    exact (div_lt_iff₀ hε).mp hs
  exact (small (fun q hq => (hp' q hq).1) hm hc).mono fun _ hn => hn.trans_lt hv

end Pythagorean.Faces.SieveBox

