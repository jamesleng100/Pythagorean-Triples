import Pythagorean.FHGeometric
import Pythagorean.FHCharacter

/-!
# Kátai gives a fixed small denominator at every persistent Fourier frequency
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Scale Fejer

variable {S : Scale} {N : ℕ → ℕ} {f : ℕ → ℕ → ℂ}

theorem pair_wave (a : S.Vec) (i H : ℕ) {p q : ℕ} (hp : p ≤ q) :
    pair (S.M i) H (sample (tone a) i) p q =
      part (S.M i) (H/q) (fun n => Fejer.wave (-((↑(q-p:ℕ):S.G i) * a i)) (n : S.G i)) := by
  unfold pair
  apply congrArg (part _ _)
  funext n
  change Fejer.wave (a i) (↑(p*n)) * conj (Fejer.wave (a i) (↑(q*n))) = _
  rw [← Fejer.wave_sub,Fejer.wave,Fejer.wave,Nat.cast_sub hp,Nat.cast_mul,Nat.cast_mul]
  exact congrArg (fun z : S.G i => ZMod.stdAddChar z) (by ring)

/-- A persistent Fourier coefficient is contained in a rational arc of
width O(1/M), with denominator and implicit constant fixed along the scale. -/
theorem frequency (hN : ∀ i, N i ≤ S.M i) (hf : ∀ i, Multiplicative (f i))
    {a : S.Vec} (ha : ¬ Silent (segment S N f * Scale.val (tone a))) :
    ∃ r C : ℕ, 0 < r ∧ ∀ᶠ i in S.U, Fejer.length ((r:S.G i) * a i) ≤ C := by
  have hn : ¬ Separated S N (sample (tone a)) :=
    fun hs => ha ((prefix_silent hN f _).mpr (katai hN hf (sample_bound _) hs))
  unfold Separated at hn
  push Not at hn
  obtain ⟨p,q,_,_,hp,hh⟩ := hn
  simp only [pair_wave a _ _ hp.le] at hh
  rw [tendsto_zero_iff_norm_tendsto_zero] at hh
  obtain ⟨ε,he,ht⟩ := persistent (fun _ => norm_nonneg _) hh
  obtain ⟨C,hC⟩ := exists_nat_gt (2/ε)
  refine ⟨q-p,C,Nat.sub_pos_of_lt hp,?_⟩
  filter_upwards [ht] with i hi
  have hl := (major_arc he hi).trans hC.le
  rw [length_neg] at hl
  exact_mod_cast hl

end Pythagorean.Cube.FH

