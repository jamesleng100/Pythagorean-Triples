import Pythagorean.FHCanonicalOrder
import Pythagorean.FHTuned
import Pythagorean.FHStrong

/-!
# Theorems 3.3 and 8.1 for the specific kernel (3.8)
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

namespace Cycles

variable (C : Cycles) {θ : ℝ}

/-- The plan of the kernel φ_{N,θ} of (3.8). -/
def plan (ht : 0 < θ) := (C.canonical ht).enlarge ht

theorem band (ht : 0 < θ) :
    (C.plan ht).W = (C.canonical ht).Q * (C.canonical ht).L * ⌈1 / θ^4⌉₊ :=
  Plan.band_enlarge _ _

theorem eventually_fits (ht : 0 < θ) : ∀ᶠ N in atTop, (C.plan ht).Fits (C.M N) := by
  filter_upwards [eventually_ge_atTop (2*(C.plan ht).W)] with N hn
  exact hn.trans (C.le N)

/-- All conclusions at the prescribed order, tolerance and parameter.
The same positive integers Q and R and the same kernel recipe work for every N
in the tail and every multiplicative f. -/
def Decomposition (s : ℕ) (ε : ℝ) (ht : 0 < θ) : Prop :=
  let P := C.plan ht
  0 < P.Q ∧ 0 < P.R ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    let K := P.K (C.M N)
    P.Fits (C.M N) ∧ PositiveKernel K ∧
    (∀ a, Fejer.fourier K a = (P.gain a:ℂ)) ∧
    ∀ f : ℕ → ℂ, Multiplicative f →
      cut N (C.M N) f = smooth N K f + Noise N K f ∧
      Plan.Structured P.Q P.R (smooth N K f) ∧ gowers s (Noise N K f) ≤ ε

theorem gives {s : ℕ} {ε : ℝ} (ht : 0 < θ)
    (hu : ∀ᶠ N in atTop, ∀ f : ℕ → ℂ, Multiplicative f →
      gowers s (Noise N ((C.plan ht).K (C.M N)) f) ≤ ε) : C.Decomposition s ε ht := by
  let P := C.plan ht
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((C.eventually_fits ht).and hu)
  refine ⟨P.period,P.R_pos,L+1,Nat.succ_pos _,?_⟩
  intro N hN
  obtain ⟨hm,h⟩ := hL N ((Nat.le_succ _).trans hN)
  refine ⟨hm,P.prob hm,Plan.multiplier_eq hm,fun f hf => ⟨?_,P.structured hm (C.le N) hf,h f hf⟩⟩
  unfold Noise
  abel

end Cycles

/-- Theorem 3.3, with (3.11) given separately by Cycles.multiplier_mono. -/
theorem theorem_3_3 (C : Cycles) {θ : ℝ} (ht : 0 < θ) : C.Decomposition 2 θ ht := by
  apply C.gives ht
  filter_upwards [C.eventually_fits ht,C.canonical_covers ht] with N hm hc
  exact fun f hf => tuned_two ht (C.canonical ht) hm (C.le N) hf (hc f hf)

/-- Theorem 8.1 for the canonical θ-kernel. The upper threshold is uniform
even in the choice of the sequence of ambient prime cycles. -/
theorem theorem_8_1 (hi : Scale.Inverse) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : ℝ, ∀ ht : 0 < θ, θ ≤ δ → ∀ C : Cycles,
      C.Decomposition s ε ht := by
  obtain ⟨δ,hd,L,h⟩ := tuned hi hs he
  refine ⟨δ,hd,?_⟩
  intro θ ht hl C
  apply C.gives ht
  filter_upwards [eventually_ge_atTop L,C.eventually_fits ht,C.canonical_covers ht] with N hn hm hc
  exact fun f hf => h θ ht hl (C.canonical ht) (C.M N) (hn.trans (C.le N)) hm N
    (C.le N) f hf (hc f hf)

end Pythagorean.Cube.FH
