import Pythagorean.Core

/-!
# A single use of atom rigidity in the reduction to a finite kernel

A non-negligible relation gives a finite list of possible values at
the first ratio after quotienting by the common stabilizer. The
remaining atom-rigidity assertion is a hypothesis about the weights.
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ Γ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ] [CommGroup Γ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

def AtomProblem (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {Λ : Type} [CommGroup Λ] [Countable Λ] (γ : D → Λ), FiniteDefect γ →
    ∀ B : Finset Λ, (¬ Rare u P {p | γ (legOne p) ∈ B}) →
    ∃ C : Finset Λ, ∀ q, γ q ∈ C

theorem FiniteDefect.map (h : FiniteDefect γ) (π : Λ →* Γ) :
    FiniteDefect (fun q => π (γ q)) := by
  classical
  obtain ⟨X,hX⟩ := h
  refine ⟨X.image π,?_⟩
  intro q r
  obtain ⟨a,ha,he⟩ := hX q r
  exact ⟨π a,Finset.mem_image_of_mem π ha,by simp only [he,map_mul]⟩

abbrev coreMap (σ : H →* Λ) (R : H →* AddAut A) (x : A) :=
  QuotientGroup.mk' (stabilizerImage σ (fixedBy σ R x))

theorem aligned_eq {g j g' j' : H} (hs : Aligned σ R g j x z t)
    (hs' : Aligned σ R g' j' x z t) :
    coreMap σ R x (σ g) = coreMap σ R x (σ g') := by
  have he := stab_congr (hs.cores.1.trans hs'.cores.1.symm)
  have h₀ : coreMap σ R x (σ g⁻¹ * σ g') = 1 :=
    (QuotientGroup.eq_one_iff _).mpr he
  rw [map_inv,map_mul,map_inv] at h₀
  exact (inv_mul_eq_one.mp h₀)

theorem Surviving.core_atom (hs : Surviving σ γ R u P L x z t)
    (he : Escape σ γ R u P) (hk : SmallKernel σ R) :
    ∃ B : Finset (Λ ⧸ stabilizerImage σ (fixedBy σ R x)),
      ¬ Rare u P {p | coreMap σ R x (γ (legOne p)) ∈ B} := by
  classical
  have h := hs.aligned he hk
  have hne : (alignedRelation σ γ R L x z t).Nonempty := by
    by_contra hn
    exact h ((Rare.empty u P).mono fun p hp => (hn ⟨p,hp⟩).elim)
  obtain ⟨_,g₀,j₀,_,_,_,h₀⟩ := hne
  let π := coreMap σ R x
  refine ⟨L.image (fun e => (π (σ e))⁻¹ * π (σ g₀)),?_⟩
  intro hr
  apply h
  apply hr.mono
  rintro p ⟨g,j,⟨e,he,hg⟩,_,_,ha⟩
  refine Finset.mem_image.mpr ⟨e,he,?_⟩
  change (π (σ e))⁻¹ * π (σ g₀) = π (γ (legOne p))
  have h' : π (σ g₀) = π (σ g) := aligned_eq h₀ ha
  rw [h',hg,map_mul,inv_mul_cancel_left]

theorem Surviving.core_finite [Countable Λ] (hs : Surviving σ γ R u P L x z t)
    (he : Escape σ γ R u P) (hk : SmallKernel σ R) (ha : AtomProblem u P) :
    ∃ C : Finset (Λ ⧸ stabilizerImage σ (fixedBy σ R x)),
      ∀ q, coreMap σ R x (γ q) ∈ C := by
  obtain ⟨B,hB⟩ := hs.core_atom he hk
  let _ : Countable (Λ ⧸ stabilizerImage σ (fixedBy σ R x)) :=
    (QuotientGroup.mk'_surjective _).countable
  exact ha _ (he.defect.map (coreMap σ R x)) B hB

end Pythagorean.Labels
