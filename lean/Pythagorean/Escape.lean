import Pythagorean.ArithRelation

/-!
# Two-term relations disappear under the escape conditions
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {r : Param → D}
  {x z t : A}

structure Escape (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A)
    (u : ι → Weights) (P : Ultrafilter ι) : Prop where
  onto : Function.Surjective σ
  defect : FiniteDefect γ
  first : escapes σ γ R u P legOne
  second : escapes σ γ R u P legTwo
  ratio : escapes σ γ R u P legRatio

theorem escapes.errors (h : escapes σ γ R u P r) (L : Finset H) (hx : x ≠ 0) (z : A) :
    Rare u P {p | ∃ g, Near σ γ L (r p) g ∧ R g x = z} := by
  let E := fun e : H => {p | ∃ g, σ g = γ (r p) ∧ R g x = R (e⁻¹) z}
  have he : ∀ i ∈ L, Rare u P (E i) := fun i _ => h x hx _
  apply (Rare.finiteUnion he).mono
  rintro p ⟨g,⟨e,he,hg⟩,hz⟩
  apply mem_iUnion₂.mpr
  refine ⟨e,he,e⁻¹*g,?_,?_⟩
  · rw [map_mul,map_inv,hg,inv_mul_cancel_left]
  · rw [map_mul]
    change R e⁻¹ (R g x) = _
    rw [hz]

theorem Escape.quotients (h : Escape σ γ R u P) (L : Finset H) :
    ∃ B : Finset H, ∀ p g k, Near σ γ L (legOne p) g → Near σ γ L (legTwo p) k →
      Near σ γ B (legRatio p) (k⁻¹*g) := by
  classical
  obtain ⟨D₀,hD⟩ := h.defect
  choose j hj using h.onto
  let f : H × H × Λ → H := fun t => j ((σ t.2.1)⁻¹ * σ t.1 * t.2.2)
  refine ⟨(L ×ˢ L ×ˢ D₀).image f,?_⟩
  rintro p g k ⟨e,he,hg⟩ ⟨d,hd,hk⟩
  obtain ⟨a,ha,heq⟩ := hD (legRatio p) (legTwo p)
  have hq : legRatio p * legTwo p = legOne p := by
    rw [show legRatio p = legOne p / legTwo p from (legOne_div_legTwo p).symm,div_mul_cancel]
  rw [hq] at heq
  refine ⟨f (e,d,a),Finset.mem_image.mpr ⟨(e,d,a),Finset.mem_product.mpr
    ⟨he,Finset.mem_product.mpr ⟨hd,ha⟩⟩,rfl⟩,?_⟩
  change σ (k⁻¹*g) = σ (j ((σ d)⁻¹ * σ e * a)) * γ (legRatio p)
  rw [map_mul,map_inv,hk,hg,heq,hj]
  simp only [mul_inv_rev]
  calc
    _ = ((γ (legTwo p))⁻¹ * γ (legTwo p)) * ((σ d)⁻¹ * σ e * a * γ (legRatio p)) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel,one_mul]

theorem Escape.third (h : Escape σ γ R u P) (L : Finset H) (hx : x ≠ 0) (z : A) :
    Rare u P (relation σ γ R L x z 0) := by
  obtain ⟨B,hB⟩ := h.quotients L
  apply (h.ratio.errors B hx (-z)).mono
  rintro p ⟨g,k,hg,hk,he⟩
  refine ⟨_,hB p g k hg hk,?_⟩
  rw [add_zero] at he
  rw [map_mul]
  change R k⁻¹ (R g x) = _
  rw [eq_neg_of_add_eq_zero_left he,map_neg]
  have eq : R k⁻¹ (R k z) = z := by
    change (R k⁻¹ * R k) z = _
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  rw [eq]

theorem Escape.dichotomy (h : Escape σ γ R u P) (hr : ¬ Rare u P (relation σ γ R L x z t)) :
    (x = 0 ∧ z = 0 ∧ t = 0) ∨ (x ≠ 0 ∧ z ≠ 0 ∧ t ≠ 0) := by
  by_cases hx : x = 0
  · left
    subst x
    have hz : z = 0 := by
      by_contra hn
      apply hr
      apply (h.second.errors L hn (-t)).mono
      rintro p ⟨g,k,_,hk,he⟩
      rw [map_zero,zero_add] at he
      exact ⟨k,hk,eq_neg_of_add_eq_zero_left he⟩
    subst z
    refine ⟨rfl,rfl,?_⟩
    by_contra ht
    apply hr
    apply (Rare.empty u P).mono
    rintro p ⟨g,k,_,_,he⟩
    simp [ht] at he
  · right
    refine ⟨hx,?_,fun ht => hr (ht.symm ▸ h.third L hx z)⟩
    intro hz
    subst z
    apply hr
    apply (h.first.errors L hx (-t)).mono
    rintro p ⟨g,k,hg,_,he⟩
    rw [map_zero,add_zero] at he
    exact ⟨g,hg,eq_neg_of_add_eq_zero_left he⟩

end Pythagorean.Labels
