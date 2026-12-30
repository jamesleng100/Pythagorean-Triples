import Pythagorean.Collision
import Pythagorean.PrimeReduction
import Pythagorean.Relations

/-!
# The finite-orbit problem, separated from the ergodic reduction
-/

noncomputable section

namespace Pythagorean.Labels

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

/-- A sufficient arithmetic form of Section 19. -/
def KernelProblem (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A H Λ : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ] [Countable Λ]
    (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A),
    SmallKernel σ R → Escape σ γ R u P → KernelInput σ γ R u P

/-- The positive-characteristic part of the problem. -/
def PrimeProblem (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A H Λ : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ] [Countable Λ]
    (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A),
    SmallKernel σ R → Escape σ γ R u P → ExcludePrime σ γ R u P

/-- The case of a fixed surviving triple whose three entries have infinite order. -/
def InfiniteProblem (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A H Λ : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ] [Countable Λ]
    (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A),
    SmallKernel σ R → Escape σ γ R u P → ∀ L x z t, Surviving σ γ R u P L x z t →
    (∀ n : ℕ, 0 < n → n • x ≠ 0 ∧ n • z ≠ 0 ∧ n • t ≠ 0) → Nonempty (Hull σ γ R z)

theorem Hull.zero {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
    (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A) : Nonempty (Hull σ γ R 0) := by
  classical
  refine ⟨{
    E := Fin 0 → ℚ
    P := 1
    M := ⊤
    stable := fun _ _ _ => AddSubgroup.mem_top _
    label := fun _ => 0
    clears := fun z => ⟨1,by norm_num,AddSubgroup.mem_top _⟩
    injective := fun _ _ _ _ _ => Subsingleton.elim _ _
    scalar := fun _ _ _ => (smul_zero _).symm
    equivariant := fun _ _ _ => (map_zero _).symm
    root := 0
    integral := AddSubgroup.mem_top _
    projects := rfl
    finite := ⟨{0},fun _ _ _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _)⟩
  }⟩

theorem kernel_of_prime_and_infinite (hp : PrimeProblem u P) (hi : InfiniteProblem u P)
    {A H Λ : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ] [Countable Λ]
    (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A)
    (hk : SmallKernel σ R) (he : Escape σ γ R u P)
    : KernelInput σ γ R u P := by
  intro L x z t hr
  by_cases hz : z = 0
  · rw [hz]
    exact Hull.zero σ γ R
  · exact hi σ γ R hk he L x z t hr
      (Surviving.no_torsion hr he (hp σ γ R hk he) hz)

theorem KernelProblem.of_parts (hp : PrimeProblem u P) (hi : InfiniteProblem u P) :
    KernelProblem u P :=
  fun σ γ R hk he => kernel_of_prime_and_infinite hp hi σ γ R hk he

end Pythagorean.Labels
