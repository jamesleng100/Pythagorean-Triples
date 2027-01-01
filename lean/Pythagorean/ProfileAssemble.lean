import Pythagorean.ProfileCompare
import Pythagorean.ProfileTable
import Pythagorean.ProfileFrame

/-!
# The arithmetic and analytic comparison for a frame
-/

noncomputable section

namespace Pythagorean.Profiles.Frame

open Gaussian Principal Residues Pythagorean.Cube Finset Filter Sieve Concentration
open scoped Classical

variable {L : Eight → Lattice} {F : Type} [CommGroup F] [Finite F] {A : D →* F}
    {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ}
    {G : ι → Type} [∀ k, CommGroup (G k)] {U : ∀ k, D →* G k}
    {f : ∀ k, F →* G k} {B : Set ℕ} {δ ρ τ : ℝ} {ℓ a J Y H₀ : ℕ}

theorem experiments (D₀ : Frame A B a H₀ τ)
    (hs : Structure) (hL : Separate L) (hn : ∀ k, 0 < N k) (hg : Tendsto N P atTop)
    (hd : 0 < δ) (hr : 0 < ρ) (ht : 0 ≤ τ)
    (ht' : 8 * (Fintype.card Eight:ℝ) * τ ≤ δ*ρ/32)
    (ht'' : Fintype.card Eight * (2*τ) ≤ ρ/4) (hu : Fixed P U f A B)
    (hl : ℓ.Prime) (ha : ℓ ≤ a) (hF : ∀ x : F, ∃ d : ℕ, x^(ℓ^d) = 1)
    (hj : (∑ p ∈ primes a, 1/(p:ℝ)^J) ≤ τ/3)
    (hy : Above L (ρ/4) Y) (hY : Y ≤ a)
    (hloss : ∀ t : Finset ℕ, (∀ p ∈ t, a < p) → (∑ p ∈ t, loss p) ≤ ρ/4)
    [NeZero (period (primes a) (J+D₀.H))] :
    ∃ W : ∀ k, D →* G k,
      ∀ᶠ k in (P : Filter ι), ∃ X : Experiment L (N k)
        (Residues.count (period (primes a) (J+D₀.H))) δ ρ (U k),
        X.residual = (fun n => quotient (U k) (D₀.C.low (f k) (W k) hl (primes a) J) n.val) ∧
          X.shift = fun i => shifts L (D₀.C.low (f k) (W k) hl (primes a) J)
            (index (period (primes a) (J+D₀.H)) i) := by
  let t := tailPrimes D₀.bad a D₀.b
  have hp : ∀ p ∈ t, Nat.Prime p := fun _ h => (mem_tail.mp h).1
  have hpa : ∀ p ∈ t, a < p := fun _ h => (tail_spec h).2.2
  have hmem : ∀ p ∈ t, p ∈ primes D₀.b ∧ p ≠ ℓ ∧ Y < p := by
    intro p h
    exact ⟨(mem_filter.mp h).1,(ha.trans_lt (hpa p h)).ne',hY.trans_lt (hpa p h)⟩
  have hdis := (split_sets D₀.cutoff D₀.incl).1
  have hQ := period_pair (s := primes a) (t := t) (fun _ h => (mem_primes.mp h).1)
    hp hdis (J+D₀.H) (D₀.K+D₀.H)
  letI : NeZero (period t (D₀.K+D₀.H)) := ⟨(period_pos hp _).ne'⟩
  have hu' : Fixed P U f A D₀.bad :=
    fun p h h' => hu p h (fun h => h' (D₀.sub h))
  choose W hw using fun k => D₀.C.correct_exists (f k) (U k)
  choose V hv using fun k => prime_hom
    (fun p => if p ≤ a ∨ p ∈ D₀.bad then 1 else W k (posNat p))
  have hv' : ∀ k, Agrees (W k) (V k) D₀.bad a := hv
  refine ⟨W,tested_experiments (V := V)
    (W := fun k => D₀.C.high (f k) (W k) t D₀.K) hs hL hQ hn hg hd hr ht ht' ht''
    D₀.sparse hu' ?_ ?_ ?_⟩
  · exact fun _ _ hψ hx => D₀.C.tested_moving hw hv' D₀.incl hu' hψ hx
  · exact fun k ψ hψ => D₀.C.high_bound hy hl D₀.depth hF hψ hmem
      (hloss t hpa) (W k) D₀.K
  exact fun k => D₀.C.tested_fit (hw k) (hv' k) D₀.cutoff D₀.incl hl ha D₀.depth
    hF hj D₀.middle D₀.tail (N k)

end Pythagorean.Profiles.Frame

