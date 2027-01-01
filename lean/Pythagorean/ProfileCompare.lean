import Pythagorean.ProfileExperiment
import Pythagorean.ProfileFit

/-!
# The two branches of the character comparison
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Principal Residues Pythagorean.Cube Finset Filter Sieve Concentration
open scoped Classical Topology

variable {L : Eight → Lattice} {F : Type} [CommGroup F] [Finite F] {A : D →* F}
    {Q R : ℕ} [NeZero Q] [NeZero R] {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ}
    {G : ι → Type} [∀ k, CommGroup (G k)] {U V : ∀ k, D →* G k}
    {f : ∀ k, F →* G k} {S : ∀ k, ZMod Q → G k} {W : ∀ k, ZMod R → G k}
    {B : Set ℕ} {E : ι → Finset ℕ} {δ ε ρ τ : ℝ}

theorem admissible_tests (hs : Structure) (hL : Separate L) (h : Q.Coprime R)
    (hn : ∀ k, 0 < N k) (hg : Tendsto N P atTop) (hr : 0 < ρ)
    (hb : Sparse B) (hu : Fixed P U f A B)
    (hv : ∀ (ψ : ∀ k, Eight → G k →* Circle) (ξ : Eight → F →* Circle),
      Restricts P f ψ ξ → (∀ i, Predictable A (ξ i)) →
      ∀ i, Moving P (fun k => (ψ k i).comp (V k)))
    (hw : ∀ k, ∀ ψ : Eight → G k →* Circle,
      (∀ i, Predictable A ((ψ i).comp (f k))) →
        ‖defect L (fun i => scalar (W k) (ψ i))‖ ≤ ρ/4)
    (hf : ∀ k, ∀ ψ : G k →* Circle, Predictable A (ψ.comp (f k)) →
      SameTest (N k) (E k) (quotient (U k) (S k)) (model (V k) (W k)) ψ)
    (he : 0 < ε) (r : Plane Q) (ψ : ∀ k, Eight → G k →* Circle) :
    ∀ᶠ k in (P : Filter ι), Admissible L r (N k) (E k) (quotient (U k) (S k)) ε ρ (ψ k) := by
  obtain ⟨ξ,hξ⟩ := fixed_test P f ψ
  by_cases hx : ∀ i, Predictable A (ξ i)
  · have hpred : ∀ᶠ k in (P : Filter ι), ∀ i, Predictable A ((ψ k i).comp (f k)) := by
      filter_upwards [hξ] with k hk i
      rw [hk i]
      exact hx i
    have hh := tested_compare hs hL h r hn hg (hv ψ ξ hξ hx) W
      (hpred.mono fun k hk => hw k _ hk) he
    filter_upwards [hpred,hh] with k hk ht
    exact ⟨_,fun i => hf k _ (hk i),ht⟩
  obtain ⟨i,hi⟩ := not_forall.mp hx
  have hh := unpredictable hs hL r hn hg hb hu hξ i hi S
  filter_upwards [Metric.tendsto_nhds.mp hh ε he] with k hk
  rw [dist_zero_right] at hk
  refine ⟨quotient (U k) (S k),fun _ _ _ _ _ => rfl,hk.le.trans (le_add_of_nonneg_right ?_)⟩
  rw [← norm_mass]
  positivity

theorem tested_experiments (hs : Structure) (hL : Separate L) (h : Q.Coprime R)
    (hn : ∀ k, 0 < N k) (hg : Tendsto N P atTop) (hd : 0 < δ) (hr : 0 < ρ)
    (ht : 0 ≤ τ) (ht' : 8 * (Fintype.card Eight:ℝ) * τ ≤ δ*ρ/32)
    (ht'' : Fintype.card Eight * (2*τ) ≤ ρ/4) (hb : Sparse B) (hu : Fixed P U f A B)
    (hv : ∀ (ψ : ∀ k, Eight → G k →* Circle) (ξ : Eight → F →* Circle),
      Restricts P f ψ ξ → (∀ i, Predictable A (ξ i)) →
      ∀ i, Moving P (fun k => (ψ k i).comp (V k)))
    (hw : ∀ k, ∀ ψ : Eight → G k →* Circle,
      (∀ i, Predictable A ((ψ i).comp (f k))) →
        ‖defect L (fun i => scalar (W k) (ψ i))‖ ≤ ρ/4)
    (hf : ∀ k, ∃ T : Finset ℕ, (T.card:ℝ) ≤ τ*(2*N k) ∧
      ∀ ψ : G k →* Circle, Predictable A (ψ.comp (f k)) →
        SameTest (N k) T (quotient (U k) (S k)) (model (V k) (W k)) ψ) :
    ∀ᶠ k in (P : Filter ι), ∃ X : Experiment L (N k) (Residues.count Q) δ ρ (U k),
      X.residual = (fun n => quotient (U k) (S k) n.val) ∧
        X.shift = fun i => shifts L (S k) (index Q i) := by
  choose T hT hfit using hf
  exact experiments_test hL hn hg hd hr ht ht' ht'' hT
    (fun _ he => admissible_tests hs hL h hn hg hr hb hu hv hw hfit he)

end Pythagorean.Profiles

