import Pythagorean.PrimeGap
import Pythagorean.DivisibilityMean

/-!
# Congruent primes and the variance of the divisor count
-/

noncomputable section

namespace Pythagorean.Faces.SieveBox

open Filter Finset Concentration PrimeScale
open scoped Topology

theorem non_sparse (p : ℕ) : ¬ Sparse {q | p < q} := by
  intro h
  have ha : Sparse {q | q ≤ p} := by
    intro ε hε
    refine ⟨p,fun t ht => ?_⟩
    have hh : t = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      (not_le.mpr (ht q hq).2.2) (ht q hq).2.1
    simpa only [hh,sum_empty] using hε
  obtain ⟨_,_,he⟩ := prime_gap (ε := 1) one_pos
  obtain ⟨q,_,_,_,hq,_⟩ := he _ (h.union ha)
  exact hq (lt_or_ge p q)

def mass (s : Finset ℕ) := ∑ q ∈ s, 1/(q:ℝ)

theorem many_congruent {p : ℕ} (hp : p.Prime) (m : ℕ) (M : ℝ) :
    ∃ s : Finset ℕ, M < mass s ∧ (∀ q ∈ s, q.Prime ∧ ¬ p ∣ q) ∧
      ∀ l ∈ s, ∀ n ∈ s, l ≡ n [MOD p^m] := by
  classical
  let R := fun a : Fin (p^m) => {q : ℕ | p < q ∧ q % (p^m) = a.val}
  have hn : ∃ a, ¬ Sparse (R a) := by
    by_contra! hh
    apply non_sparse p
    apply (Sparse.biUnion (s := univ) (E := R) fun i _ => hh i).mono
    intro q hq
    let a : Fin (p^m) := ⟨q % (p^m),Nat.mod_lt _ (pow_pos hp.pos _)⟩
    exact Set.mem_iUnion₂.mpr ⟨a,mem_univ _,hq,rfl⟩
  obtain ⟨a,ha⟩ := hn
  by_contra h
  refine ha (Sparse.of_bound (M := M) fun s hs => le_of_not_gt fun hm => h ⟨s,hm,?_,?_⟩)
  · intro q hq
    obtain ⟨ht,hlt,_⟩ := hs q hq
    exact ⟨ht,fun hu => hlt.ne ((Nat.prime_dvd_prime_iff_eq hp ht).mp hu)⟩
  exact fun l hl n hn => ((hs l hl).2.2).trans ((hs n hn).2.2).symm

def count (s : Finset ℕ) (n : ℕ) := ∑ q ∈ s, flag (q ∣ n)
def cost (s : Finset ℕ) (n : ℕ) := (count s n - mass s)^2

variable {s : Finset ℕ}

theorem cost_limit (hs : ∀ q ∈ s, Nat.Prime q) :
    Tendsto (fun X => mean X (cost s)) atTop (𝓝 (∑ q ∈ s, variance q)) := by
  have ht := tendsto_finsetSum s (fun p hp => tendsto_finsetSum s fun q hq =>
    centered_limit (hs p hp) (hs q hq))
  have he : cost s = fun n => ∑ p ∈ s, ∑ q ∈ s, centered p n * centered q n := by
    funext n
    rw [cost,count,mass,← sum_sub_distrib,sq,sum_mul]
    simp only [mul_sum,centered]
  rw [he]
  have hh (p : ℕ) (hp : p ∈ s) :
      (∑ q ∈ s, if p = q then variance p else 0) = variance p := by
    simp [hp]
  have hh' : (∑ p ∈ s, ∑ q ∈ s, if p = q then variance p else 0) =
      ∑ p ∈ s, variance p := sum_congr rfl hh
  rw [hh'] at ht
  simpa only [mean_sum] using ht

theorem cost_bound (hs : ∀ q ∈ s, Nat.Prime q) (hm : 0 < mass s) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 1 N, cost s n) ≤ 2 * mass s * N := by
  have hv : (∑ q ∈ s, variance q) < 2 * mass s := by
    have hl : (∑ q ∈ s, variance q) ≤ mass s :=
      sum_le_sum fun q _ => sub_le_self _ (by positivity)
    linarith
  have hl := (cost_limit hs).comp (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
  filter_upwards [hl.eventually (gt_mem_nhds hv),eventually_gt_atTop 0] with N hN hn
  change mean N (cost s) < _ at hN
  rw [mean,interval,Nat.floor_natCast] at hN
  exact ((div_lt_iff₀ (by positivity : (0:ℝ) < N)).mp hN).le

end Pythagorean.Faces.SieveBox

