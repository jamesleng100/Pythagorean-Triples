import Pythagorean.PrimeCluster

/-!
# Prime sets with a gap in the set of their differences of logarithms
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Finset Real

def Gap (δ ε : ℝ) (s : Finset ℕ) : Prop :=
  ∃ p ∈ s, ∃ q ∈ s, δ ≤ log (q:ℝ) - log p ∧ log (q:ℝ) - log p ≤ ε

theorem thin_blocks {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Y : ℕ, ∀ (m : ℕ), Y ≤ m → ∀ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ m < p ∧ p ≤ 16*m) → ¬ Gap δ ε s →
      ∑ p ∈ s, log (p:ℝ) ≤ m := by
  classical
  obtain ⟨T,_,hT,ht⟩ := finite_cover_balls_of_compact
    (show IsCompact (Set.Icc (0:ℝ) (log 16)) from isCompact_Icc) (half_pos he)
  let t := hT.toFinset
  let c := 1/(16*((t.card:ℝ)+1))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨δ,hδ,Y,h⟩ := small_cluster hc
  refine ⟨δ,hδ,Y+1,?_⟩
  intro m hm s hs hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let r := fun p : ℕ => log (p:ℝ) - log (m:ℝ)
  let A := fun a : ℝ => s.filter fun p => dist (r p) a < ε/2
  have hu (p) (hp : p ∈ s) : ∃ a ∈ t, p ∈ A a := by
    have hr : r p ∈ Set.Icc (0:ℝ) (log 16) := by
      have hv : (m:ℝ) < p := by exact_mod_cast (hs p hp).2.1
      refine ⟨sub_nonneg.mpr (Real.log_le_log hm' hv.le),?_⟩
      have hw := Real.log_le_log (hm'.trans hv)
        (show (p:ℝ) ≤ 16*m by exact_mod_cast (hs p hp).2.2)
      rw [Real.log_mul (by norm_num) hm'.ne'] at hw
      unfold r
      linarith
    obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp (ht hr)
    exact ⟨a,hT.mem_toFinset.mpr ha,mem_filter.mpr ⟨hp,ha'⟩⟩
  have hb (a : ℝ) : ∑ p ∈ A a, log (p:ℝ) ≤ c*(16*m) := by
    apply h _ _ (by positivity)
    · intro p hp
      obtain ⟨hp',h₁,h₂⟩ := hs p (mem_filter.mp hp).1
      exact ⟨hp',by omega,by exact_mod_cast h₂⟩
    intro p hp q hq
    obtain ⟨hp',hp''⟩ := mem_filter.mp hp
    obtain ⟨hq',hq''⟩ := mem_filter.mp hq
    have hd := (dist_triangle_right (r q) (r p) a).trans_lt
      ((add_lt_add hq'' hp'').trans_eq (add_halves _))
    rw [Real.dist_eq] at hd
    apply le_of_not_gt
    intro hg
    apply hn
    refine ⟨p,hp',q,hq',hg.le,?_⟩
    unfold r at hd
    linarith [(le_abs_self _).trans hd.le]
  have hh : ∑ p ∈ s, log (p:ℝ) ≤ ∑ a ∈ t, ∑ p ∈ A a, log (p:ℝ) := by
    simp only [A,sum_filter]
    rw [sum_comm (s := t)]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨a,ha,ha'⟩ := hu p hp
    have hl := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hs p hp).1.pos)
    apply le_trans _ (single_le_sum (f := fun z => if dist (r p) z < ε/2 then log (p:ℝ) else 0)
      (fun z _ => by split <;> first | exact hl | exact le_rfl) ha)
    rw [if_pos (mem_filter.mp ha').2]
  refine hh.trans ((sum_le_sum fun a _ => hb a).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hz : ((t.card:ℝ)+1)*(c*(16*m)) = m := by
    unfold c
    field_simp
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ c*(16*m))).trans_eq hz

end Pythagorean.PrimeScale

