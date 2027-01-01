import Pythagorean.FHChain
import Pythagorean.FHDilation
import Pythagorean.FHCommonRows

/-!
# A single lower cutoff giving pairwise cancellation for every sampled family
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

/-- The prefix may have an arbitrary ambient prime. -/
structure Prefix where
  M : ℕ
  N : ℕ
  prime : M.Prime
  le : N ≤ M

instance (X : Prefix) : Fact X.M.Prime := ⟨X.prime⟩

def Pair (B : ℕ) (τ : ℝ) (s t : Stage) :=
  ∀ X Y : Prefix, B ≤ X.N → B ≤ Y.N → ∀ f : ℕ → ℂ, Multiplicative f →
    ∀ K D : ℕ, B ≤ K → 0 < D → B ≤ D →
      ∀ r a : ℕ, Valid K X.N D r → Valid K Y.N D a →
        ‖Sampling.inner D (fun n => t.test Y.M Y.N f (a*n))
          (fun n => s.test X.M X.N f (r*n))‖ ≤ τ

variable {τ : ℝ} {s t : Stage}

theorem Follows.eventually (h : Follows τ s t) : ∀ᶠ B in atTop, Pair B τ s t := by
  obtain ⟨_,hd,η,he,hu,b,hb,hc⟩ := h
  obtain ⟨L,hL⟩ := exists_nat_gt ((2*(t.size:ℝ)+8*t.T.Q)/η)
  filter_upwards [hc,eventually_ge_atTop L,eventually_ge_atTop (2*s.size),
    eventually_ge_atTop (2*t.size)] with B hB hl hs ht
  intro X Y hx hy f hf K D hk hD hD' r a hr ha
  have hm := s.fits (hs.trans (hx.trans X.le))
  have hm' := t.fits (ht.trans (hy.trans Y.le))
  have hp := hB Y.M (hy.trans Y.le) hm' Y.N Y.le f hf s.T.Q s.T.period (s.period_le.trans hb)
  have hh : 2*(t.size:ℝ) + 8*t.T.Q ≤ η*D := by
    rw [mul_comm η]
    exact (div_le_iff₀ he).mp (hL.le.trans (Nat.cast_le.mpr (hl.trans hD')))
  have hq : t.T.Q ≤ K := t.period_le.trans (by omega)
  exact (dilated_test t.T.period s.T.period hd (Nat.cast_nonneg _) (Nat.cast_nonneg _) he.le
    (t.test_slow hm' Y.le hf) (t.test_bounded hm' Y.le hf) hp
    (s.test_slow hm X.le hf) (s.test_bounded hm X.le hf) ha.1
    (Nat.Coprime.of_dvd_right (Nat.dvd_factorial t.T.period hq) ha.2.1)
    hD ha.2.2.1 ha.2.2.2 hr.1 hr.2.2.1 hh).trans hu

variable {I : Finset Stage} {d : ℕ} {δ : ℕ → ℕ → ℝ}

theorem Chain.separate (h : Chain d δ τ I) :
    ∀ᶠ B in atTop, ∀ X : Stage → Prefix, (∀ s ∈ I, B ≤ (X s).N) →
      ∀ f : ℕ → ℂ, Multiplicative f → ∀ K, B ≤ K →
        Sampling.Separated I B K τ (fun s => (X s).N)
          (fun s => s.test (X s).M (X s).N f) := by
  have hp (s t : I) : ∀ᶠ B in atTop, Follows τ s t → Pair B τ s t := by
    by_cases h' : Follows τ s t
    · exact h'.eventually.mono fun _ h _ => h
    exact Eventually.of_forall fun _ he => (h' he).elim
  filter_upwards [eventually_all.mpr (fun s : I => eventually_all.mpr (hp s))] with B hb
  intro X hX f hf K hK D hD hD' _ s hs t ht hne r a hr ha
  rcases h.ordered s hs t ht hne with h|h
  · rw [inner_symm]
    exact hb ⟨s,hs⟩ ⟨t,ht⟩ h _ _ (hX s hs) (hX t ht) f hf K D hK hD hD' r a hr ha
  exact hb ⟨t,ht⟩ ⟨s,hs⟩ h _ _ (hX t ht) (hX s hs) f hf K D hK hD hD' a r ha hr

theorem Chain.fits (I : Finset Stage) :
    ∀ᶠ L in atTop, ∀ s ∈ I, ∀ X : Prefix, L ≤ X.N → s.T.Fits X.M := by
  filter_upwards [eventually_ge_atTop (2 * I.sup Stage.size)] with L hl
  intro s hs X hx
  exact s.fits ((Nat.mul_le_mul_left 2 (le_sup (f := Stage.size) hs)).trans
    (hl.trans (hx.trans X.le)))

end Fixed

end Pythagorean.Cube.FH
