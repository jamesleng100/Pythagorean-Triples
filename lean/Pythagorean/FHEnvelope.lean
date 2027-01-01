import Pythagorean.FHRows

/-!
# A bound by one short correlation per prefix length
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

variable {K N D r : ℕ} {f v : ℕ → ℂ}

/-- Zero is a dummy choice when the indicated bucket is empty. -/
def Eligible (K N D r : ℕ) : Prop :=
  r = 0 ∨ (r ∈ Icc 1 N ∧ r.Coprime K.factorial ∧ size K N r = D)

theorem eligible_approx (h : Eligible K N D r) (hl : D < K) (hr : r ≠ 0) :
    0 < r ∧ r.Coprime K.factorial ∧ D*r ≤ N ∧ N < (D+1)*r := by
  obtain ⟨hm,hc,he⟩ := h.resolve_left hr
  have hp := (mem_Icc.mp hm).1
  have hd : N/r = D := by unfold size at he; omega
  exact ⟨hp,hc,(Nat.le_div_iff_mul_le hp).mp hd.ge,
    (Nat.div_lt_iff_lt_mul hp).mp (by omega)⟩

def probe (D r : ℕ) (f v : ℕ → ℂ) := if r = 0 then 0 else row D r f v

theorem probe_bound (hD : 0 < D) (r : ℕ) (hf : Multiplicative f) (hv : ∀ n, ‖v n‖ ≤ 2) :
    ‖probe D r f v‖ ≤ 2 := by
  unfold probe
  split
  · simp
  rw [row,part,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : 0 < (D:ℝ))]
  refine (norm_sum_le _ _).trans ?_
  have he (d : ℕ) (hd : d ∈ Icc 1 D) : ‖f d*v (r*d)‖ ≤ 2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.disk d (mem_Icc.mp hd).1)).trans (hv _)
  exact (sum_le_sum he).trans_eq (by simp [Nat.card_Icc,nsmul_eq_mul,mul_comm])

theorem maximize (K N D : ℕ) (f v : ℕ → ℂ) :
    ∃ r, Eligible K N D r ∧ ∀ s, Eligible K N D s → ‖probe D s f v‖ ≤ ‖probe D r f v‖ := by
  classical
  let A := (Icc 0 N).filter (Eligible K N D)
  have hm (s : ℕ) : s ∈ A ↔ Eligible K N D s := by
    unfold A
    rw [mem_filter]
    exact ⟨And.right,fun hs => ⟨mem_Icc.mpr ⟨Nat.zero_le _,hs.elim
      (fun e => e.le.trans (Nat.zero_le _)) (fun h => (mem_Icc.mp h.1).2)⟩,hs⟩⟩
  obtain ⟨r,hr,h⟩ := exists_max_image A (fun r => ‖probe D r f v‖)
    ⟨0,(hm 0).mpr (Or.inl rfl)⟩
  exact ⟨r,(hm r).mp hr,fun s hs => h s ((hm s).mpr hs)⟩

theorem assemble (hk : 0 < K) (N : ℕ) (w : ℕ → ℝ) :
    (∑ r ∈ Icc 1 N, clean K r * size K N r * w (size K N r)) / (N:ℝ) =
      ∑ D ∈ Icc 1 K, bucket K N D * w D := by
  unfold bucket
  simp only [div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm (s := Icc 1 K)]
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun r hr => ?_)
  rw [sum_eq_single_of_mem _ (size_mem hk hr)]
  · simp [flag]
  intro D _ hd
  simp [flag,Ne.symm hd]

/-- For all large N the same budget works, regardless of the chosen maximizing
cofactors, the function or the bounded test. -/
theorem envelope (hk : 1 < K) :
    ∀ᶠ N in atTop, ∀ f : ℕ → ℂ, Multiplicative f → ∀ v : ℕ → ℂ,
      ∃ R : ℕ → ℕ, (∀ D, Eligible K N D (R D)) ∧
        ‖sampled K N (fun n => f n * v n)‖ ≤
          ∑ D ∈ Icc 1 K, budget K D * ‖probe D (R D) f v‖ := by
  filter_upwards [buckets_eventual hk] with N h
  intro f hf v
  choose R hr hr' using fun D => maximize K N D f v
  refine ⟨R,hr,?_⟩
  have hp : 0 < K := by omega
  rw [sampling_id K N hf v,part,norm_div,Complex.norm_natCast]
  refine le_trans ?_ (sum_le_sum (s := Icc 1 K) (fun D hD =>
    mul_le_mul_of_nonneg_right (h D hD) (norm_nonneg (probe D (R D) f v))))
  rw [← assemble hp N (fun D => ‖probe D (R D) f v‖)]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun r hR => ?_))
    (by positivity)
  refine (slice_norm hp hR hf v).trans ?_
  by_cases hc : r.Coprime K.factorial
  · have hv := hr' (size K N r) r (Or.inr ⟨hR,hc,rfl⟩)
    have hx : r ≠ 0 := (show 0 < r from (mem_Icc.mp hR).1).ne'
    rw [probe,if_neg hx] at hv
    exact mul_le_mul_of_nonneg_left hv (mul_nonneg (flag_bounds _).1 (Nat.cast_nonneg _))
  simp [clean,flag,hc]

end Sampling

end Pythagorean.Cube.FH
