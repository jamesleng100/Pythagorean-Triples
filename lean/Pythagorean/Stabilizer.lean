import Pythagorean.PrimeReduction

/-!
# Simultaneous equality of the three kernel stabilizers

The null set is independent of the lift and of the element of the
kernel. Only finitely many possible differences of the original labels
enter the exceptional set.
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

def fixedBy (σ : H →* Λ) (R : H →* AddAut A) (x : A) : Set H :=
  {k | σ k = 1 ∧ R k x = x}

def Aligned (σ : H →* Λ) (R : H →* AddAut A) (g j : H) (x z t : A) : Prop :=
  fixedBy σ R (R g x) = fixedBy σ R t ∧ fixedBy σ R (R j z) = fixedBy σ R t

theorem SmallKernel.differences (hk : SmallKernel σ R) (x : A) :
    ∃ B : Finset A, ∀ k, σ k = 1 → R k x - x ∈ B := by
  classical
  obtain ⟨B,hB⟩ := hk x
  exact ⟨B.image (fun y => y - x),fun k he => Finset.mem_image.mpr ⟨_,hB k he,rfl⟩⟩

theorem difference_apply (R : H →* AddAut A) (g k : H) (x : A) :
    R g (R (g⁻¹*k*g) x - x) = R k (R g x) - R g x := by
  rw [map_sub]
  change (R g * R (g⁻¹*k*g)) x - _ = (R k * R g) x - _
  rw [← map_mul,← map_mul,← mul_assoc, mul_inv_cancel_left]

theorem Escape.exceptional (he : Escape σ γ R u P) (L : Finset H) (X Z W : Finset A) :
    ∃ E, Rare u P E ∧ ∀ p ∉ E, ∀ x ∈ X, ∀ z ∈ Z, ∀ t ∈ W,
      p ∈ relation σ γ R L x z t → ((x = 0 ↔ t = 0) ∧ (z = 0 ↔ t = 0)) := by
  let bad := fun x z t => {p | p ∈ relation σ γ R L x z t ∧
    ¬ ((x = 0 ↔ t = 0) ∧ (z = 0 ↔ t = 0))}
  have hr (x z t) : Rare u P (bad x z t) := by
    by_cases h : Rare u P (relation σ γ R L x z t)
    · exact h.mono fun _ hp => hp.1
    · apply (Rare.empty u P).mono
      rintro p ⟨_,hp⟩
      exact hp (by rcases he.dichotomy h with h' | h' <;> tauto)
  refine ⟨⋃ x ∈ X, ⋃ z ∈ Z, ⋃ t ∈ W, bad x z t,
    Rare.finiteUnion fun x _ => Rare.finiteUnion fun z _ => Rare.finiteUnion fun t _ => hr x z t,?_⟩
  intro p hp x hx z hz t ht hh
  by_contra hn
  exact hp (mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨z,hz,mem_iUnion₂.mpr ⟨t,ht,hh,hn⟩⟩⟩)

theorem Escape.stabilizers (he : Escape σ γ R u P) (hk : SmallKernel σ R)
    (L : Finset H) (x z t : A) :
    ∃ E, Rare u P E ∧ ∀ p ∉ E, ∀ g j,
      Near σ γ L (legOne p) g → Near σ γ L (legTwo p) j →
      R g x + R j z + t = 0 → Aligned σ R g j x z t := by
  obtain ⟨X,hX⟩ := hk.differences x
  obtain ⟨Z,hZ⟩ := hk.differences z
  obtain ⟨W,hW⟩ := hk.differences t
  obtain ⟨E,hE,hn⟩ := he.exceptional L X Z W
  refine ⟨E,hE,?_⟩
  intro p hp g j hg hj h
  have ho (k : H) (h₀ : σ k = 1) :
      (R k (R g x) = R g x ↔ R k t = t) ∧ (R k (R j z) = R j z ↔ R k t = t) := by
    have ha := hX (g⁻¹*k*g) (by simp [h₀])
    have hb := hZ (j⁻¹*k*j) (by simp [h₀])
    have hh := hn p hp _ ha _ hb _ (hW k h₀) ⟨g,j,hg,hj,by
      rw [difference_apply,difference_apply,sub_add_sub_comm,sub_add_sub_comm,← map_add,
        ← map_add,h,map_zero,sub_zero]⟩
    have hf (d : H) (a : A) : R (d⁻¹*k*d) a - a = 0 ↔ R k (R d a) = R d a := by
      rw [← (R d).injective.eq_iff, map_zero,difference_apply,sub_eq_zero]
    rwa [hf,hf,sub_eq_zero] at hh
  constructor
  · ext k
    exact and_congr_right fun hk => (ho k hk).1
  · ext k
    exact and_congr_right fun hk => (ho k hk).2

def alignedRelation (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A)
    (L : Finset H) (x z t : A) : Set Param :=
  {p | ∃ g j, Near σ γ L (legOne p) g ∧ Near σ γ L (legTwo p) j ∧
    R g x + R j z + t = 0 ∧ Aligned σ R g j x z t}

theorem Surviving.aligned (h : Surviving σ γ R u P L x z t)
    (he : Escape σ γ R u P) (hk : SmallKernel σ R) :
    ¬ Rare u P (alignedRelation σ γ R L x z t) := by
  obtain ⟨E,hE,hn⟩ := he.stabilizers hk L x z t
  intro hr
  apply h
  apply (hE.union hr).mono
  rintro p ⟨g,j,hg,hj,heq⟩
  by_cases hp : p ∈ E
  · exact Or.inl hp
  · exact Or.inr ⟨g,j,hg,hj,heq,hn p hp g j hg hj heq⟩

end Pythagorean.Labels
