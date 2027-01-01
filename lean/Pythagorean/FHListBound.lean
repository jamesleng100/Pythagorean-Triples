import Pythagorean.FHSeparation

/-!
# Uniform control of the sum of errors over a finite family of parameter choices
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

variable {I : Finset Stage} {d : ℕ} {δ : ℕ → ℕ → ℝ} {ε : ℝ}

def charge (s : Stage) (X : Prefix) (f : ℕ → ℂ) :=
  l1 (s.gap X.M X.N f)

def Cheap (I : Finset Stage) (L : ℕ) (ε : ℝ) :=
  ∀ X : Stage → Prefix, (∀ s ∈ I, L ≤ (X s).N) → ∀ f : ℕ → ℂ, Multiplicative f →
    (∑ s ∈ I, charge s (X s) f) ≤ I.card * ε

theorem Chain.bound (he : 0 < ε) (h : Chain d δ ((ε^2/108)^2/2) I)
    (ht : 8 ≤ I.card * (ε^2/108)^2) : ∀ᶠ L in atTop, Cheap I L ε := by
  obtain ⟨B,hB⟩ := h.separate.exists
  obtain ⟨L,hL,hc⟩ := common I (by positivity : 0 < ε^2/108) ht B
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop L,Chain.fits I] with J hb hl ha
  intro X hn f hf
  have hm (s) (hs : s ∈ I) := ha s hs (X s) (hn s hs)
  let v (s : Stage) := s.test (X s).M (X s).N f
  have hv (s) (hs : s ∈ I) := s.test_bounded (hm s hs) (X s).le hf
  have ht' := hc (fun s => (X s).N) (fun s hs => hl.trans (hn s hs)) v hv
    (hB X (fun s hs => hb.trans (hn s hs)) f hf) f hf
  have he' (s : Stage) (hs : s ∈ I) : 2 * ε * charge s (X s) f ≤
      ε^2 + ‖part (X s).N (X s).N (fun n => f n * v s n)‖ := by
    have hu : charge s (X s) f ^ 2 ≤ ‖part (X s).N (X s).N (fun n => f n * v s n)‖ :=
      s.test_corr (hm s hs) (X s).le (hL.trans_le (hl.trans (hn s hs))) f
    linarith [sq_nonneg (ε - charge s (X s) f)]
  have hx := sum_le_sum he'
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hx
  apply le_of_mul_le_mul_left _ he
  linarith only [hx,ht']

/-- The family and both bounds precede the probability law. The estimate is
valid even with different prefix and cycle lengths chosen for every term. -/
theorem test_list (ho : AtOrder d) (hδ : ∀ Q R, 0 < Q → 0 < R → 0 < δ Q R)
    (he : 0 < ε) :
    ∃ I : Finset Stage, I.Nonempty ∧ (∀ s ∈ I, Suitable d δ s) ∧
      ∃ B : ℕ, 0 < B ∧ (∀ s ∈ I, s.size ≤ B) ∧ Cheap I (2*B) ε := by
  obtain ⟨j,hj,h⟩ := enough (by positivity : 0 < ε^2/108)
  obtain ⟨I,hI,hc⟩ := chain ho hδ (by positivity : 0 < (ε^2/108)^2/2) j
  rw [← hI] at h hj
  obtain ⟨L,hl⟩ := eventually_atTop.mp (hc.bound he h)
  let B := (I.sup Stage.size + L) + 1
  refine ⟨I,card_pos.mp hj,hc.good,B,Nat.succ_pos _,?_,hl _ (by unfold B; omega)⟩
  intro s hs
  have := le_sup (f := Stage.size) hs
  unfold B
  omega

end Fixed

end Pythagorean.Cube.FH
