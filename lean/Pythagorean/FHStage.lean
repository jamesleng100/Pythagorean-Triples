import Pythagorean.FHNormalize
import Pythagorean.FHPeriodicTest

/-!
# Normalized tests given by increments of ordered positive smoothings
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

namespace Stage
variable (s : Stage) {M N : ℕ} [Fact M.Prime] {f : ℕ → ℂ}

def size (s : Stage) := s.P.R * s.T.Q + s.T.R

theorem right_le : s.T.R ≤ s.size := Nat.le_add_left _ _
theorem left_le : s.P.R ≤ s.size :=
  (Nat.le_mul_of_pos_right _ s.T.period).trans (Nat.le_add_right _ _)
theorem period_le : s.T.Q ≤ s.size := s.T.period_le.trans (s.T.size_le.trans s.right_le)

omit [Fact M.Prime] in
theorem fits (h : 2*s.size ≤ M) : s.T.Fits M := Plan.fit_of s.right_le h

theorem gap_bounded (hm : s.T.Fits M) (hn : N ≤ M) (hf : Multiplicative f)
    (x : ZMod M) : ‖s.gap M N f x‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add ((s.T.structured hm hn hf).1 x)
    ((s.P.structured (s.refines.fits hm) hn hf).1 x)).trans_eq (by norm_num))

theorem gap_slow (hm : s.T.Fits M) (hn : N ≤ M) (hf : Multiplicative f) :
    Slow M s.T.Q s.size (fun n => s.gap M N f n) := by
  have hu (P : Plan) (h : P.Fits M) :
      Slow M P.Q P.R (fun n => smooth N (P.K M) f n) := by
    intro n
    simp only [Nat.cast_add]
    exact (le_div_iff₀ (Nat.cast_pos.mpr (Fact.out : M.Prime).pos : (0:ℝ) < M)).mp
      ((P.structured h hn hf).2.1 n)
  have hp := hu s.P (s.refines.fits hm)
  have ht := hu s.T hm
  obtain ⟨k,hk⟩ := s.refines.1
  have hl : k ≤ s.T.Q := hk.symm ▸ Nat.le_mul_of_pos_left k s.P.period
  intro n
  have hb := difference_many hp n k
  rw [← hk] at hb
  have hc := hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _))
  simp only [gap,Error,Pi.sub_apply]
  rw [sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Nat.cast_nonneg M)).trans ?_
  rw [add_mul,size,Nat.cast_add (s.P.R * s.T.Q) s.T.R,Nat.cast_mul s.P.R]
  exact (add_le_add (ht n) hc).trans_eq (by ring)

def test (s : Stage) (M N : ℕ) [Fact M.Prime] (f : ℕ → ℂ) :=
  normalize N M (fun n => s.gap M N f n)

theorem test_bounded (hm : s.T.Fits M) (hn : N ≤ M) (hf : Multiplicative f) :
    ∀ n, ‖s.test M N f n‖ ≤ 2 :=
  normalize_bounded (Fact.out : M.Prime).pos hn (fun n => s.gap_bounded hm hn hf n)

theorem test_slow (hm : s.T.Fits M) (hn : N ≤ M) (hf : Multiplicative f) :
    Slow N s.T.Q s.size (s.test M N f) :=
  normalize_slow (Fact.out : M.Prime).pos hn (s.gap_slow hm hn hf)

theorem test_corr (hm : s.T.Fits M) (hn : N ≤ M) (hp : 0 < N) (f : ℕ → ℂ) :
    l1 (s.gap M N f)^2 ≤ ‖part N N (fun n => f n * s.test M N f n)‖ := by
  rw [test,normalize_corr hp]
  exact gap_corr hm hn f

def CancelsUpTo (s : Stage) (B : ℕ) (η : ℝ) :=
  ∀ᶠ L : ℕ in atTop, ∀ M : ℕ, ∀ [Fact M.Prime], L ≤ M → s.T.Fits M →
    ∀ N : ℕ, N ≤ M → ∀ f : ℕ → ℂ, Multiplicative f →
      ∀ q : ℕ, 0 < q → q ≤ B → Cancels N q η (s.test M N f)

theorem test_cancel (B : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : Stage, s.P.Good 1 ε → s.CancelsUpTo B η := by
  obtain ⟨ε,hε,L,h⟩ := two_periodic B he
  refine ⟨ε,hε,?_⟩
  intro s hs
  filter_upwards [eventually_ge_atTop L] with L' hL
  intro M hM hm ht N hn f hf q hq hb
  exact normalize_cancels (Fact.out : M.Prime).pos hn (h M (hL.trans hm) q hq hb
    (s.gap M N f) (s.gap_bounded ht hn hf)
      ((gap_two ht hn f).trans (hs M (s.refines.fits ht) N hn f hf)))

end Stage

end Fixed

end Pythagorean.Cube.FH
