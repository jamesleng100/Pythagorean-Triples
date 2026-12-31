import Pythagorean.SignalRescale
import Pythagorean.SignalPartition

/-!
# Moving phases with pointwise limit one have constant residue means
-/

noncomputable section

namespace Pythagorean.Signal

open Filter Finset Pythagorean.Cube
open scoped Topology

variable {ι : Type} {d : PrimeScale.Data ι Circle} {Q : ℕ} {c : ℂ}

theorem TendsOne.residues (hd : TendsOne d) (hc : CommonMean d c) (hQ : 0 < Q) :
    ∀ (a : Fin Q) (t : ℝ), Tendsto (classSum d Q a t) d.P (𝓝 (c/Q)) := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    intro a t
    letI : NeZero Q := ⟨hQ.ne'⟩
    choose v hv using fun b : Fin Q => class_limit d Q b t
    have ht : ∑ b, v b = c := by
      apply tendsto_nhds_unique _ (hc t)
      simpa only [class_total hQ] using tendsto_finsetSum univ fun b _ => hv b
    have hn (b : Fin Q) (hb : ¬b.val.Coprime Q) : v b = c/(Q:ℂ) := by
      obtain ⟨p,r,j,hp,hr,hl,hj,hq,hb'⟩ := reduce_nonunit hQ b hb
      apply tendsto_nhds_unique (hv b)
      have hu := class_divide hd hp t (ih r hl hr ⟨j,hj⟩ (t-Real.log p))
      change Tendsto (classSum d (p*r) (p*j) t) d.P (𝓝 (c/↑(p*r:ℕ))) at hu
      rw [← hq,← hb'] at hu
      exact hu
    have hu (b e : Fin Q) (hb : b.val.Coprime Q) (he : e.val.Coprime Q) : v b = v e :=
      sub_eq_zero.mp (tendsto_nhds_unique ((hv b).sub (hv e)) (hd.units_equal hb he t))
    have he := hv a
    rwa [partition_force hQ v ht hn hu a] at he

theorem TendsOne.uniform (hd : TendsOne d) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ CommonMean d c ∧
      ∀ (Q : ℕ) (a : Fin Q) (t : ℝ), Tendsto (classSum d Q a t) d.P (𝓝 (c/Q)) := by
  obtain ⟨c,hc,hu⟩ := hd.common_mean
  exact ⟨c,hc,hu,fun _ a => hd.residues hu (Nat.zero_lt_of_lt a.isLt) a⟩

end Pythagorean.Signal

