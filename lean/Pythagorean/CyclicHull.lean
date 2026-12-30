import Pythagorean.CyclicAction
import Pythagorean.KernelProblem

/-!
# Constructing the integral-label lift in the cyclic tensor product

After the prime problem, the only further input here is finiteness
of the normalized orbit in the canonical rationalization.
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

/-- The finite-orbit conclusion in the canonical tensor product. -/
def RationalFinite (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A) (z : A) : Prop :=
  ExactFinite σ γ (actionQ R z) (intoQ R z (baseLabel R z))

theorem RationalFinite.hull (hf : RationalFinite σ γ R z)
    (hi : Function.Injective (intoQ R z)) : Nonempty (Hull σ γ R z) := by
  classical
  let _ : Countable (CyclicQ R z) := spanQ_countable _
  let B := (intoQ R z).toAddMonoidHom.range
  let f := fun y : CyclicQ R z => (Function.invFun (intoQ R z) y).val
  have hB (y) : y ∈ B ↔ ∃ a, intoQ R z a = y := Iff.rfl
  have he (a : cyclic R z) : f (intoQ R z a) = a.val :=
    congrArg Subtype.val (Function.leftInverse_invFun hi a)
  refine ⟨{
    E := CyclicQ R z
    P := actionQ R z
    M := B
    stable := ?_
    label := f
    clears := ?_
    injective := ?_
    scalar := ?_
    equivariant := ?_
    root := intoQ R z (baseLabel R z)
    integral := ⟨_,rfl⟩
    projects := he _
    finite := hf
  }⟩
  · intro g y hy
    obtain ⟨a,rfl⟩ := (hB _).mp hy
    rw [actionQ_symm]
    exact ⟨_,rfl⟩
  · intro y
    obtain ⟨k,hk,a,ha⟩ := embedQ_clears y
    exact ⟨k,hk,a,ha.symm⟩
  · intro y hy w hw hh
    obtain ⟨a,rfl⟩ := (hB _).mp hy
    obtain ⟨b,rfl⟩ := (hB _).mp hw
    rw [he,he] at hh
    exact congrArg (intoQ R z) (Subtype.ext hh)
  · intro k y hy
    obtain ⟨a,rfl⟩ := (hB _).mp hy
    rw [← map_nsmul,he,he]
    rfl
  · intro g y hy
    obtain ⟨a,rfl⟩ := (hB _).mp hy
    rw [actionQ_symm,he,he,AddEquiv.eq_symm_apply]
    exact congrArg Subtype.val ((cyclicAction R z g).apply_symm_apply a)

/-- The infinite-order problem phrased entirely in terms of an orbit.
    No varying auxiliary groups or integral subgroups occur in its conclusion. -/
def RationalProblem (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A H Λ : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ] [Countable Λ]
    (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A),
    SmallKernel σ R → Escape σ γ R u P → ∀ L x z t, Surviving σ γ R u P L x z t →
    (∀ n : ℕ, 0 < n → n • x ≠ 0 ∧ n • z ≠ 0 ∧ n • t ≠ 0) → RationalFinite σ γ R z

theorem KernelProblem.of_rational (hp : PrimeProblem u P) (hf : RationalProblem u P) :
    KernelProblem u P := by
  apply KernelProblem.of_parts hp
  intro A H Λ _ _ _ _ _ σ γ R hk he L x z t hs hn
  apply (hf σ γ R hk he L x z t hs hn).hull
  exact intoQ_injective fun _ hv n hn' => hs.cyclic_torsion_free hk he (hp σ γ R hk he) hv n hn'

end Pythagorean.Labels
