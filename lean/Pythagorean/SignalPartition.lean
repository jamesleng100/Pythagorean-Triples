import Pythagorean.SignalClasses

/-!
# An equidistribution identity for the means on residue classes
-/

noncomputable section

namespace Pythagorean.Signal

open Filter Finset Pythagorean.Cube
open scoped Topology Classical

variable {ι : Type} {d : PrimeScale.Data ι Circle} {Q : ℕ}

theorem class_limit (d : PrimeScale.Data ι Circle) (Q a : ℕ) (t : ℝ) :
    ∃ z : ℂ, Tendsto (classSum d Q a t) d.P (𝓝 z) := by
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds
    (d.P.map (classSum d Q a t)) (le_principal_iff.mpr (show ∀ᶠ i in (d.P : Filter ι),
      classSum d Q a t i ∈ Metric.closedBall (0:ℂ) 1 from Eventually.of_forall fun i => by
        rw [Metric.mem_closedBall,dist_zero_right]
        apply average_bound (d.pos t i)
        intro n
        unfold byResidue phaseAt
        split <;> simp [Circle.norm_coe]))
  exact ⟨z,hz⟩

theorem class_total (hQ : 0 < Q) (t : ℝ) (i : ι) :
    (∑ a : Fin Q, classSum d Q a t i) = average (d.length t i) (phaseAt (d.η i)) := by
  simp only [classSum,average,← sum_div]
  rw [sum_comm]
  refine congrArg (· / (d.length t i:ℂ)) (sum_congr rfl fun n _ => ?_)
  let a : Fin Q := ⟨n%Q,Nat.mod_lt _ hQ⟩
  rw [sum_eq_single_of_mem a (mem_univ a)]
  · exact if_pos rfl
  intro b _ hb
  exact if_neg (fun h => hb (Fin.ext (Eq.symm h)))

theorem partition_force {c : ℂ} (hQ : 0 < Q) (v : Fin Q → ℂ) (ht : ∑ a, v a = c)
    (hn : ∀ a : Fin Q, ¬a.val.Coprime Q → v a = c/(Q:ℂ))
    (hu : ∀ a b : Fin Q, a.val.Coprime Q → b.val.Coprime Q → v a = v b) :
    ∀ a, v a = c/(Q:ℂ) := by
  intro a
  by_cases ha : a.val.Coprime Q
  · let U := univ.filter (fun b : Fin Q => b.val.Coprime Q)
    have hU : 0 < U.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    have he : (∑ b, (v b - c/Q)) = 0 := by
      rw [sum_sub_distrib,ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_div_cancel₀ _ (by exact_mod_cast hQ.ne' : (Q:ℂ) ≠ 0),sub_self]
    have hh : (∑ b, (v b - c/Q)) = U.card * (v a - c/Q) := by
      rw [← nsmul_eq_mul,← sum_const]
      rw [show U = univ.filter (fun b : Fin Q => b.val.Coprime Q) from rfl,sum_filter]
      refine sum_congr rfl fun b _ => ?_
      split
      · rename_i hb
        rw [hu _ _ hb ha]
      rename_i hb
      rw [hn _ hb,sub_self]
    rw [hh] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hU.ne'))
  exact hn _ ha

end Pythagorean.Signal

