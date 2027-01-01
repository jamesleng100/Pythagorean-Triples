import Pythagorean.ProfileKeep
import Pythagorean.ProfileTest

/-!
# An experiment whose approximating function can depend on the test
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Principal Residues Finset Filter Concentration Pythagorean.Cube
open scoped Classical

variable {Q N : ℕ} [NeZero Q] {L : Eight → Lattice} {E : Finset ℕ} {ε ρ δ τ : ℝ}
    {G : Type} [CommGroup G] {S : ZMod Q → G} {U : D →* G}

theorem build_test (hL : Separate L) (hn : 0 < N) (hd : 0 < δ) (hr : 0 < ρ)
    (he : 0 ≤ ε) (hc : (Residues.count Q:ℝ)*ε ≤ δ*ρ/32)
    (ht : 0 ≤ τ) (ht' : 8 * (Fintype.card Eight:ℝ) * τ ≤ δ*ρ/32)
    (hu : Fintype.card Eight * (2*τ) ≤ ρ/4) (hE : (E.card:ℝ) ≤ τ*(2*N))
    (hm : ∀ r : Plane Q, mass L r N ≤ (4+δ/8) / Residues.count Q)
    (hl : ∀ r : Plane Q, ∀ ψ, Admissible L r N E (quotient U S) ε ρ ψ) :
    ∃ X : Experiment L N (Residues.count Q) δ ρ U,
      X.residual = (fun n => quotient U S n.val) ∧ X.shift = fun i => shifts L S (index Q i) := by
  have hb : 2 * (∑ z ∈ sample L N, flag (bad L E z)) ≤ δ*ρ/32 * scale N := by
    refine (mul_le_mul_of_nonneg_left (bad_bound hL ht hE) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right ht' (scale_pos N).le)
  let X : Experiment L N (Residues.count Q) δ ρ U :=
    { windows := to_windows hd hr he hc hb hm
      residual := fun n => quotient U S n.val
      shift := fun i => shifts L S (index Q i)
      scalar := fun i hi => keep_test hn hE hu (hl (index Q i)) hi }
  exact ⟨X,rfl,rfl⟩

theorem experiments_test {ι : Type} {P : Ultrafilter ι} {M : ι → ℕ}
    {A : ι → Type} [∀ k, CommGroup (A k)]
    {V : ∀ k, D →* A k} {W : ∀ k, ZMod Q → A k} {T : ι → Finset ℕ}
    (hL : Separate L) (hn : ∀ k, 0 < M k) (hg : Tendsto M P atTop)
    (hd : 0 < δ) (hr : 0 < ρ)
    (ht : 0 ≤ τ) (ht' : 8 * (Fintype.card Eight:ℝ) * τ ≤ δ*ρ/32)
    (hu : Fintype.card Eight * (2*τ) ≤ ρ/4) (hE : ∀ k, ((T k).card:ℝ) ≤ τ*(2*M k))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ r : Plane Q, ∀ ψ : ∀ k, Eight → A k →* Circle,
      ∀ᶠ k in (P : Filter ι), Admissible L r (M k) (T k) (quotient (V k) (W k)) ε ρ (ψ k)) :
    ∀ᶠ k in (P : Filter ι), ∃ X : Experiment L (M k) (Residues.count Q) δ ρ (V k),
      X.residual = (fun n => quotient (V k) (W k) n.val) ∧
        X.shift = fun i => shifts L (W k) (index Q i) := by
  let ε := δ*ρ/32/(Residues.count Q:ℝ)
  have hQ : 0 < (Residues.count Q:ℝ) := by unfold Residues.count; positivity
  have he : 0 < ε := by unfold ε; positivity
  have hc : (Residues.count Q:ℝ)*ε ≤ δ*ρ/32 := (mul_div_cancel₀ _ hQ.ne').le
  have hh := eventually_all.mpr fun r : Plane Q =>
    eventually_all_tests (X := fun k => Eight → A k →* Circle)
      (fun k ψ => Admissible L r (M k) (T k) (quotient (V k) (W k)) ε ρ ψ)
      (hl ε he r)
  filter_upwards [hg.eventually (small_mass (Q := Q) hL (by positivity : 0 < δ/8)),
    hh] with k hm hk
  exact build_test hL (hn k) hd hr he.le hc ht ht' hu (hE k) hm hk

end Pythagorean.Profiles

