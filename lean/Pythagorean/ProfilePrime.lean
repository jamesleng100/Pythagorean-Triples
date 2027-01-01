import Pythagorean.SpreadFinal
import Pythagorean.ProfileAssemble

/-!
# Positive-characteristic Fourier profiles under cyclic structure

The low valuation table and the required spread of the differences are
both chosen before the finite group, its maps and the exceptional set.
-/

noncomputable section

namespace Pythagorean

open Gaussian Principal Residues Finset Filter Sieve Concentration
open scoped Classical

namespace Profiles

variable {L : Eight → Lattice} {ℓ : ℕ} {δ ρ : ℝ}

theorem accuracy (hd : 0 < δ) (hr : 0 < ρ) :
    ∃ τ : ℝ, 0 < τ ∧ 8 * (Fintype.card Eight:ℝ) * τ ≤ δ*ρ/32 ∧
      Fintype.card Eight * (2*τ) ≤ ρ/4 := by
  let k := (Fintype.card Eight:ℝ)
  have hk : 0 < k := by unfold k; positivity
  let τ := min (δ*ρ/32 / (8*k)) (ρ/4 / (k*2))
  refine ⟨τ,by unfold τ; positivity,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*k)).mp (min_le_left _ _)
  rw [← mul_assoc,mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < k*2)).mp (min_le_right _ _)

theorem threshold (hs : Cube.Structure) (hL : Separate L) (ℓ : ℕ) (hr : 0 < ρ) :
    ∃ Y a : ℕ, ℓ ≤ a ∧ Above L (ρ/4) Y ∧ Y ≤ a ∧
      ∀ t : Finset ℕ, (∀ p ∈ t, a < p) → (∑ p ∈ t, loss p) ≤ ρ/4 := by
  obtain ⟨Y,hY⟩ := PrimeWave.small_cases hs hL (by positivity : 0 < ρ/4)
  obtain ⟨Z,hZ⟩ := loss_tail (by positivity : 0 < ρ/4)
  refine ⟨Y,max ℓ (max Y Z),by omega,hY,by omega,fun t ht => ?_⟩
  exact (hZ t fun p hp => lt_of_le_of_lt (by omega) (ht p hp)).le

end Profiles

theorem Cube.Structure.prime_profile (hs : Cube.Structure) {ℓ : ℕ} (hl : ℓ.Prime) :
    FourierProfile ℓ := by
  intro L hL δ η ρ hd he hr
  obtain ⟨τ,ht,h₁,h₂⟩ := Profiles.accuracy hd hr
  obtain ⟨Y,a,ha,hy,hY,hloss⟩ := Profiles.threshold hs hL ℓ hr
  have hpr : ∀ p ∈ primes a, Nat.Prime p := fun _ hp => (mem_primes.mp hp).1
  obtain ⟨J,_,hj⟩ := deep_cutoff hpr (by positivity : 0 < τ/3)
  let M := period (primes a) (J+2)
  letI : NeZero M := ⟨(period_pos hpr _).ne'⟩
  obtain ⟨b,H₀,hb⟩ := Spacing.spread_clocks hL hl hd M
  refine ⟨Profiles.listBound M,b,?_⟩
  intro P N hn hg G _ U F _ _ hF f u _ hB
  let B := {r | ¬ ∀ᶠ n in (P : Filter ℕ), U n (posNat r) = f n (u r)}
  obtain ⟨A,hA⟩ := prime_hom u
  have hu : Profiles.Fixed P U f A B := by
    intro p hp h
    rw [hA p hp]
    exact Classical.byContradiction h
  obtain ⟨D₀⟩ := Profiles.frame_exists A (show Sparse B from hB) a H₀ ht
  let Q := period (primes a) (J+D₀.H)
  letI : NeZero Q := ⟨(period_pos hpr _).ne'⟩
  have hdv : ℓ^D₀.H ∣ Q :=
    (pow_dvd_pow ℓ (Nat.le_add_left D₀.H J)).trans (dvd_prod_of_mem _ (mem_primes.mpr ⟨hl,ha⟩))
  obtain ⟨W,hw⟩ := D₀.experiments hs hL hn hg hd hr ht.le h₁ h₂ hu hl ha hF hj.le hy hY hloss
  refine ⟨Residues.count Q,Fintype.card_pos,?_⟩
  filter_upwards [hw] with k hk
  obtain ⟨X,hx,hs'⟩ := hk
  exact ⟨X,Profiles.period_signals (M := M) (Q := Q) hl he
    (D₀.C.baseTable (f k) (W k) (primes a) J) (f k (D₀.C.mark hl))
    (fun x => Profiles.clock ℓ D₀.H x.val) X hx hs' (hb D₀.H D₀.precision Q hdv)⟩

end Pythagorean

