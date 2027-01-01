import Pythagorean.FHEnlarge

/-!
# Choosing the least factorial and the integer limsup from (3.2)–(3.4)
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

/-- A choice of the ambient prime cycle for each prefix length.
No upper bound on the enlargement factor is needed. -/
structure Cycles where
  M : ℕ → ℕ
  prime : ∀ N, (M N).Prime
  le : ∀ N, N ≤ M N

namespace Cycles

instance (C : Cycles) (N : ℕ) : Fact (C.M N).Prime := ⟨C.prime N⟩

variable (C : Cycles) {θ : ℝ}

/-- The quantity W(N,q,θ) in (3.2) is bounded by b for every sufficiently
large N. Written as a universal statement to include empty spectra. -/
def EventuallyBounded (θ : ℝ) (q b : ℕ) : Prop :=
  ∀ᶠ N in atTop, ∀ f : ℕ → ℂ, Multiplicative f → ∀ a : ZMod (C.M N),
    θ^2 ≤ ‖Fejer.fourier (cut N (C.M N) f) a‖ →
      Fejer.length ((q : ZMod (C.M N))*a) ≤ b

theorem exists_index (ht : 0 < θ) :
    ∃ k : ℕ, ∃ b : ℕ, C.EventuallyBounded θ k.factorial b := by
  obtain ⟨r,hr,h⟩ := factorial_cover ht
  let P : Plan := ⟨r.factorial,r,Nat.factorial_pos _,hr⟩
  refine ⟨r,P.W,?_⟩
  filter_upwards [eventually_ge_atTop (2*P.W)] with N hN
  exact h (C.M N) (hN.trans (C.le N)) N (C.le N)

open scoped Classical

/-- Q(θ) is the factorial of this index. -/
def index (ht : 0 < θ) := Nat.find (C.exists_index ht)

theorem index_spec (ht : 0 < θ) :
    ∃ b : ℕ, C.EventuallyBounded θ (C.index ht).factorial b :=
  Nat.find_spec (C.exists_index ht)

theorem index_min (ht : 0 < θ) {k b : ℕ} (h : C.EventuallyBounded θ k.factorial b) :
    C.index ht ≤ k :=
  Nat.find_min' (C.exists_index ht) ⟨b,h⟩

/-- The limsup in (3.3) is the least eventual upper bound, since all the
cyclic lengths are integers and have a common bound eventually. -/
def radius (ht : 0 < θ) := Nat.find (C.index_spec ht)

theorem radius_spec (ht : 0 < θ) :
    C.EventuallyBounded θ (C.index ht).factorial (C.radius ht) :=
  Nat.find_spec (C.index_spec ht)

theorem radius_min (ht : 0 < θ) {b : ℕ}
    (h : C.EventuallyBounded θ (C.index ht).factorial b) :
    C.radius ht ≤ b :=
  Nat.find_min' (C.index_spec ht) h

/-- Q and V from (3.2) and (3.3), before the additional factor in (3.8). -/
def canonical (ht : 0 < θ) : Plan :=
  ⟨(C.index ht).factorial,⌈(C.radius ht:ℝ)/(C.index ht).factorial⌉₊ + 1,
    Nat.factorial_pos _,Nat.succ_pos _⟩

theorem le_band (ht : 0 < θ) : C.radius ht ≤ (C.canonical ht).W := by
  let Q := (C.index ht).factorial
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := (div_le_iff₀ hp).mp (Nat.le_ceil ((C.radius ht:ℝ) / Q))
  rw [mul_comm] at h
  change C.radius ht ≤ Q * (⌈(C.radius ht:ℝ)/Q⌉₊ + 1)
  refine le_trans ?_ (Nat.mul_le_mul_left Q (Nat.le_succ _))
  exact_mod_cast h

theorem canonical_covers (ht : 0 < θ) :
    ∀ᶠ N in atTop, ∀ f : ℕ → ℂ, Multiplicative f →
      (C.canonical ht).Covers θ (cut N (C.M N) f) := by
  filter_upwards [C.radius_spec ht] with N h
  exact fun f hf a ha => (h f hf a ha).trans (C.le_band ht)

end Cycles

end Pythagorean.Cube.FH
