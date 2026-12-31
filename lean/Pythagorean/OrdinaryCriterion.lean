import Pythagorean.EffectiveGenuine
import Pythagorean.PrimeEscape
import Pythagorean.CommutingCriterion

/-!
# Reduction of principal units to an ordinary density problem

The remaining input is stated for genuine homomorphisms. Each
difference from 1 is nilpotent with no bound on the index.
-/

noncomputable section

namespace Pythagorean

open Labels Sieve Set Filter Successive Infinitesimal
open scoped Topology

namespace Commuting

def PositiveArea (E : Set Param) :=
  ¬ Tendsto (area (E.indicator fun _ => (1:ℝ))) atTop (𝓝 0)

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def FullEquation (η : D →* Rˣ) (x z t : M) (p : Param) :=
  (η (posNat p.first) : R) • x + (η (posNat p.second) : R) • z +
    (η (posNat p.third) : R) • t = 0

theorem full_equation (η : D →* Rˣ) (x z t : M) (p : Param)
    (h : lhs η p • x + rhs η p • z + t = 0) : FullEquation η x z t p := by
  have hh := congrArg ((η (posNat p.third):R) • ·) h
  have hs : posNat p.third * legOne p = posNat p.first := by rw [mul_comm,legOne,div_mul_cancel]
  have ht : posNat p.third * legTwo p = posNat p.second := by rw [mul_comm,legTwo,div_mul_cancel]
  simp only [smul_add,smul_zero,← mul_smul,lhs,rhs,← Units.val_mul,← map_mul,hs,ht] at hh
  exact hh

def OrdinaryProblem (K : Type) [Field K] : Prop :=
  ∀ {R M : Type} [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
    (η : D →* Rˣ), (∀ q, IsNilpotent ((η q:R)-1)) →
    ∀ x z t : M, Faithful R x → Faithful R z →
    ∀ E, PositiveArea E → (∀ p ∈ E, FullEquation η x z t p) → FinitePrimeValues η

theorem principal_of_ordinary {K : Type} [Field K] {P : Ultrafilter Five}
    (hp : (P : Filter Five) ≤ five) (ht : RotationTest weights P)
    (h : OrdinaryProblem K) : PrincipalProblem K weights P := by
  intro R M _ _ _ _ g I hi hu hg ha E x z t he
  by_contra hn
  have he' : PositiveArea E := fun hh => hn ((transfer.mono hp) _
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) hh)
  obtain ⟨m,hl⟩ := effective_module M I
  have hf : FinitePrimeValues hg.hom := h hg.hom (hg.nilpotent hu)
    (⟨x,he.first.killed⟩ : killedBy M I) (⟨z,he.second.killed⟩ : killedBy M I)
    (⟨t,he.third.killed⟩ : killedBy M I) (he.first.faithful hl) (he.second.faithful hl)
    E he' (fun p h' => full_equation _ _ _ _ _ (he.effective_data hl hg p h'))
  exact hn (escape_prime_values hp ht.first hf (he.infinite hn hi hg ha) (he.determines hg))

end Commuting

open Commuting

theorem partitionRegular_of_ordinary {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : FixedGridCancellation)
    (hs₁ : ∀ p : ℕ, ∀ [Fact p.Prime], ScalarProblem (1 : D →* (ZMod p)ˣ) weights P)
    (hs₂ : ScalarProblem square weights P)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], OrdinaryProblem (ZMod p))
    (hu₂ : OrdinaryProblem ℚ) (had : AdditiveEstimate)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_arithmetic hp ha hs₁ hs₂ (fun p _ =>
    principal_of_ordinary (K := ZMod p) hp hr.rotation (hu₁ p))
    (principal_of_ordinary (K := ℚ) hp hr.rotation hu₂) had hr

end Pythagorean

