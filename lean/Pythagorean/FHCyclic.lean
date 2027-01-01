import Pythagorean.FHOrder
import Pythagorean.FHTransfer
import Pythagorean.FHStructure

/-!
# Frantzikinakis–Host theorem 1.1 on every sufficiently large cycle
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

/-- On the original cycle of length N, with N representing zero, the
remainder has small Gowers norm. The slowly changing part is defined on all
natural numbers. Here d+1 is the Gowers order. -/
theorem structure_cyclic {d : ℕ} (ho : AtOrder d) (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∃ Q R L : ℕ, 0 < Q ∧ 0 < R ∧ 0 < L ∧ ∀ N : ℕ, ∀ [NeZero N], L ≤ N →
      ∀ f : ℕ → ℂ, Multiplicative f → ∃ g : ℕ → ℂ,
        (∀ n, ‖g n‖ ≤ 1) ∧ (∀ n, ‖g (n+Q) - g n‖ ≤ (R:ℝ)/N) ∧
        moment d (cut N N (fun n => f n - g n)) ≤ ε^(2^(d+1)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨L,δ,hδ,ht⟩ := transfer s he
  obtain ⟨Q,R,hq,hr,hu⟩ := structure_of_available (ho δ hδ)
  refine ⟨Q,R,max L (2*R),hq,hr,lt_of_lt_of_le (by omega : 0 < 2*R) (le_max_right _ _),?_⟩
  intro N hN hn f hf
  obtain ⟨M,hp,ha,hb⟩ := Nat.exists_prime_lt_and_le_two_mul N (NeZero.ne _)
  letI : Fact M.Prime := ⟨hp⟩
  obtain ⟨K,_,_,_,hk⟩ := hu M (((max_le_iff.mp hn).2).trans ha.le)
  obtain ⟨hs,he'⟩ := hk N ha.le f hf
  let g (n : ℕ) := smooth N K f n
  refine ⟨g,fun n => hs.1 n,fun n => ?_,?_⟩
  · unfold g
    rw [Nat.cast_add]
    exact (hs.2.1 n).trans (div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr (NeZero.pos N)) (Nat.cast_le.mpr ha.le))
  let u := cut N M f - smooth N K f
  have hu' (x : ZMod M) : ‖u x‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (cut_bound hf.disk x) (hs.1 x)).trans_eq (by norm_num))
  have heq : cut N N (fun n => f n - g n) = trim N N u := by
    funext x
    obtain ⟨hx,hx'⟩ := mem_Icc.mp (place_mem x)
    have hj : place ((place x : ℕ) : ZMod M) = place x :=
      place_cast (mem_Icc.mpr ⟨hx,hx'.trans ha.le⟩)
    simp only [trim,cut,u,g,Pi.sub_apply,hj,if_pos hx']
  rw [heq]
  exact ht N M (max_le_iff.mp hn).1 ha.le hb u hu' he'

/-- A formulation indexed by the usual Gowers order s, with the two
summands displayed explicitly on the first N integers. -/
theorem structure_all_lengths {s : ℕ} (ho : AtOrder (s-1)) (hs : 2 ≤ s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ Q R L : ℕ, 0 < Q ∧ 0 < R ∧ 0 < L ∧ ∀ N : ℕ, ∀ [NeZero N], L ≤ N →
      ∀ f : ℕ → ℂ, Multiplicative f → ∃ g : ℕ → ℂ, ∃ u : ZMod N → ℂ,
        (∀ n ∈ Icc 1 N, f n = g n + u n) ∧ (∀ n, ‖g n‖ ≤ 1) ∧
        (∀ n, ‖g (n+Q) - g n‖ ≤ (R:ℝ)/N) ∧
        moment (s-1) u ≤ ε^(2^s) := by
  obtain ⟨Q,R,L,hq,hr,hl,ht⟩ := structure_cyclic ho (by omega) he
  refine ⟨Q,R,L,hq,hr,hl,?_⟩
  intro N hN hn f hf
  obtain ⟨g,hg,hg',hu⟩ := ht N hn f hf
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hu
  refine ⟨g,cut N N (fun n => f n - g n),?_,hg,hg',hu⟩
  intro n h
  rw [cut,place_cast h,if_pos (mem_Icc.mp h).2]
  abel

end Pythagorean.Cube.FH

