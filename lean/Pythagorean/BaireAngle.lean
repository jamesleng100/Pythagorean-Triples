import Pythagorean.LocalCells

/-!
# Detecting escape to infinity by a single real frequency

The parameter is chosen in an intersection of countably many
dense open sets. This avoids a measurability assumption on the
set of locally continuous frequencies.
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter Real
open scoped Topology

variable {r ε : ℝ} {g : D → ℝ}

theorem interval_hit (z : Circle) (t : ℝ) (he : 0 < ε) (hr : π / ε < |r|) :
    ∃ s : ℝ, dist t s < ε ∧ Circle.exp (s*r) = z := by
  let y := z / Circle.exp (t*r)
  have hp := (div_pos pi_pos he).trans hr
  have hn := abs_pos.mp hp
  refine ⟨(y:ℂ).arg / r + t,?_,?_⟩
  · rw [dist_comm,Real.dist_eq,add_sub_cancel_right,abs_div,div_lt_iff₀ hp]
    exact (Complex.abs_arg_le_pi _).trans_lt ((div_lt_iff₀' he).mp hr)
  rw [add_mul,div_mul_cancel₀ _ hn,Circle.exp_add,Circle.exp_arg,div_mul_cancel]

def unbounded (g : D → ℝ) := ∀ C : ℝ, ∃ᶠ q in near, C < |g q|

def approximation (g : D → ℝ) (z : Circle) (d n : ℕ) :=
  {s : ℝ | ∃ q ∈ cell (d+1) (1/(n+1:ℝ)), dist (Circle.exp (s*g q)) z < 1/(n+1:ℝ)}

theorem open_approximation (g : D → ℝ) (z : Circle) (d n : ℕ) :
    IsOpen (approximation g z d n) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨q,hq,ht⟩
  have hh := (Circle.exp.continuous.comp (continuous_id.mul_const (g q))).continuousAt
    (x := t)
  filter_upwards [hh.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ht)] with s hs
  exact ⟨q,hq,hs⟩

theorem dense_approximation (h : unbounded g) (z : Circle) (d n : ℕ) :
    Dense (approximation g z d n) := by
  intro t
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hp : 0 < 1/(n+1:ℝ) := by positivity
  obtain ⟨q,h₁,h₂⟩ := ((h (π/ε)).and_eventually (cell_mem (Nat.succ_pos d) hp)).exists
  obtain ⟨s,hs,he⟩ := interval_hit z t hε h₁
  exact ⟨s,⟨q,h₂,by rw [he,dist_self]; exact hp⟩,hs⟩

theorem dense_clusters (h : unbounded g) (z : ℕ → Circle) :
    ∃ t : ℝ, ∀ i, MapClusterPt (z i) near (fun q => Circle.exp (t*g q)) := by
  let V := fun p : ℕ × ℕ × ℕ => approximation g (z p.1) p.2.1 p.2.2
  obtain ⟨t,ht⟩ := (dense_iInter_of_isOpen (f := V) (fun _ => open_approximation _ _ _ _)
    (fun _ => dense_approximation h _ _ _)).nonempty
  refine ⟨t,fun i => mapClusterPt_iff_frequently.mpr ?_⟩
  intro s hs hn
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨d,hd,δ,hδ,hh⟩ := eventually_near.mp hn
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (lt_min hε hδ))).exists
  obtain ⟨q,hq,hc⟩ := mem_iInter.mp ht (i,d-1,n)
  rw [Nat.sub_add_cancel hd] at hq
  exact hh q ⟨hq.1,hq.2.trans (lt_min_iff.mp hn).2⟩
    (he (hc.trans (lt_min_iff.mp hn).1))

theorem bounded_from_clusters
    (h : ∀ t : ℝ, {z | MapClusterPt z near (fun q => Circle.exp (t*g q))}.Finite) :
    ∃ C : ℝ, ∀ᶠ q in near, |g q| ≤ C := by
  by_contra hn
  have hu : unbounded g := by
    intro C hc
    exact hn ⟨C,hc.mono fun _ hq => le_of_not_gt hq⟩
  have hi : (Icc (0:ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
  have hs : (Circle.exp '' Icc (0:ℝ) 1).Infinite :=
    hi.image (Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]))
  have : Infinite (Circle.exp '' Icc (0:ℝ) 1) := hs.to_subtype
  let e := Infinite.natEmbedding (Circle.exp '' Icc (0:ℝ) 1)
  let z := fun n => (e n).val
  have hz : Function.Injective z := fun _ _ hh => e.injective (Subtype.ext hh)
  obtain ⟨t,ht⟩ := dense_clusters hu z
  exact Set.infinite_range_of_injective hz ((h t).subset (range_subset_iff.mpr ht))

end Pythagorean.Local

