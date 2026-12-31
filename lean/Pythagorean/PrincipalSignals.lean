import Pythagorean.PrincipalExperiment
import Pythagorean.PrincipalSequence

/-!
# The scalar analytic target for general varying groups

The parameter p is one in characteristic zero. Then the finite group is
trivial. The alternative with a cyclic unit shift requires p prime.
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Equiv Filter Concentration
open scoped Classical

variable {L : Eight → Lattice} {N C B p b : ℕ} {δ η ρ : ℝ}
    {G : Type} [CommGroup G] {U : D →* G}

structure Exponents (E : Experiment L N C δ ρ U) (p b B : ℕ) (η : ℝ) where
  g : G
  e : Fin C → Eight → ℕ
  few : FewModulo (fun n => U (posNat n.val)) E.residual g B (η/2)
  good : Set (Fin C)
  bad : empirical (@id (Fin C)) goodᶜ ≤ δ/16
  bases : Finset (Eight → G)
  size : bases.card ≤ B
  cover : ∀ r ∈ good, ∃ z ∈ bases, E.shift r = augment g (e r) z
  ε : ℝ
  nonneg : 0 ≤ ε
  small : Fintype.card (Perm Four) * ε < (δ/16)/(B+1)
  spread : Dispersed (empirical (@id (Fin C))) good
    (fun r i => (pairedTime (e r) i : ZMod (p^b))) ε

def Signals (E : Experiment L N C δ ρ U) (p b B : ℕ) (η : ℝ) :=
  FewRatios (fun n => U (posNat n.val)) E.residual B (η/2) ∨
    (p.Prime ∧ Nonempty (Exponents E p b B η))

theorem signals_control {T : Scheme} {k : ℕ} (ht : ∀ [Fact p.Prime], T ∈ models (ZMod p))
    (hd : 0 < δ) (hr : 0 ≤ ρ) (E : Experiment L N C δ ρ (T.project k))
    (h : Signals E p b B η) : LocalControl (Trial.ofExperiment hd hr E) B (p^b) η := by
  rcases h with hh|⟨hp,⟨S⟩⟩
  · exact Or.inl hh
  haveI : Fact p.Prime := ⟨hp⟩
  exact Or.inr ⟨p,b,inferInstance,rfl,ht,⟨⟨S.g,S.e,S.few,S.good,S.bad,S.bases,S.size,
    S.cover,S.ε,S.nonneg,S.small,S.spread⟩⟩⟩

def FourierProfile (p : ℕ) : Prop :=
  ∀ L : Eight → Lattice, Separate L → ∀ δ η ρ : ℝ, 0 < δ → 0 < η → 0 < ρ →
    ∃ B b : ℕ, ∀ (P : Ultrafilter ℕ) (N : ℕ → ℕ), (∀ i, 0 < N i) → Tendsto N P atTop →
    ∀ (G : ℕ → Type) [∀ i, CommGroup (G i)] (U : ∀ i, D →* G i)
      (F : Type) [CommGroup F] [Finite F], (∀ x : F, ∃ a : ℕ, x^(p^a) = 1) →
    ∀ (f : ∀ n, F →* G n) (u : ℕ → F), (∀ᶠ n in (P : Filter ℕ), Function.Injective (f n)) →
      Sparse {r | ¬ ∀ᶠ n in (P : Filter ℕ), U n (posNat r) = f n (u r)} →
      ∃ C, 0 < C ∧ ∀ᶠ n in (P : Filter ℕ), ∃ E : Experiment L (N n) C δ ρ (U n),
        Signals E p b B η

end Pythagorean.Principal

