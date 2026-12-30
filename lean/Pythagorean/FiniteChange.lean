import Pythagorean.Stabilizer

/-!
# Changing the quotient map by a finite list

Both escape and finite defect survive this operation. If the lifts are
required to be exact afterwards, fixed right errors may instead be
absorbed into the first two labels on a non-negligible subevent.
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ δ β : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A} {r : Param → D}

def FiniteChange (γ δ : D → Λ) : Prop :=
  ∃ X : Finset Λ, ∀ q, ∃ e ∈ X, γ q = e * δ q

theorem FiniteChange.symm (h : FiniteChange γ δ) : FiniteChange δ γ := by
  classical
  obtain ⟨X,hX⟩ := h
  refine ⟨X.image Inv.inv,?_⟩
  intro q
  obtain ⟨e,he,h⟩ := hX q
  exact ⟨e⁻¹, Finset.mem_image_of_mem _ he,by rw [h,inv_mul_cancel_left]⟩

theorem FiniteChange.trans (h : FiniteChange γ δ) (k : FiniteChange δ β) :
    FiniteChange γ β := by
  classical
  obtain ⟨X,hX⟩ := h
  obtain ⟨Y,hY⟩ := k
  refine ⟨(X ×ˢ Y).image (fun p => p.1*p.2),?_⟩
  intro q
  obtain ⟨a,ha,he⟩ := hX q
  obtain ⟨b,hb,hf⟩ := hY q
  exact ⟨a*b,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩, by
    rw [he,hf,mul_assoc]⟩

theorem FiniteChange.defect (h : FiniteChange γ δ) (k : FiniteDefect γ) : FiniteDefect δ := by
  classical
  obtain ⟨X,hX⟩ := h
  obtain ⟨Y,hY⟩ := k
  let f := fun p : Λ × Λ × Λ × Λ => p.1⁻¹ * p.2.1 * p.2.2.1 * p.2.2.2
  refine ⟨(X ×ˢ X ×ˢ X ×ˢ Y).image f,?_⟩
  intro q r
  obtain ⟨a,ha,ea⟩ := hX (q*r)
  obtain ⟨b,hb,eb⟩ := hX q
  obtain ⟨c,hc,ec⟩ := hX r
  obtain ⟨d,hd,ed⟩ := hY q r
  refine ⟨f (a,b,c,d),Finset.mem_image.mpr ⟨(a,b,c,d),Finset.mem_product.mpr
    ⟨ha,Finset.mem_product.mpr ⟨hb,Finset.mem_product.mpr ⟨hc,hd⟩⟩⟩,rfl⟩,?_⟩
  change δ (q*r) = δ q * δ r * (a⁻¹ * b * c * d)
  calc
    _ = a⁻¹ * (a * δ (q*r)) := (inv_mul_cancel_left _ _).symm
    _ = _ := by rw [← ea,ed,eb,ec]; ac_rfl

theorem FiniteChange.lift (h : FiniteChange γ δ) (ho : Function.Surjective σ) :
    ∃ B : Finset H, ∀ q, ∃ e ∈ B, γ q = σ e * δ q := by
  classical
  obtain ⟨X,hX⟩ := h
  choose j hj using ho
  refine ⟨X.image j,?_⟩
  intro q
  obtain ⟨a,ha,hq⟩ := hX q
  exact ⟨j a,Finset.mem_image_of_mem _ ha,by rw [hj,hq]⟩

theorem escapes.change (h : escapes σ γ R u P r) (ho : Function.Surjective σ)
    (hf : FiniteChange γ δ) : escapes σ δ R u P r := by
  obtain ⟨B,hB⟩ := hf.symm.lift ho
  intro a ha b
  apply (h.errors B ha b).mono
  rintro p ⟨g,hg,he⟩
  obtain ⟨e,he',hf⟩ := hB (r p)
  exact ⟨g,⟨e,he',hg.trans hf⟩,he⟩

theorem Escape.change (h : Escape σ γ R u P) (hf : FiniteChange γ δ) :
    Escape σ δ R u P :=
  ⟨h.onto,hf.defect h.defect,h.first.change h.onto hf,h.second.change h.onto hf,
    h.ratio.change h.onto hf⟩

theorem FiniteChange.errors (h : FiniteChange γ δ) (ho : Function.Surjective σ)
    (L : Finset H) : ∃ B : Finset H, ∀ q g, Near σ γ L q g →
    ∃ e ∈ B, σ (g*e⁻¹) = δ q := by
  classical
  obtain ⟨X,hX⟩ := h.lift ho
  refine ⟨(L ×ˢ X).image (fun p => p.1*p.2),?_⟩
  rintro q g ⟨a,ha,hg⟩
  obtain ⟨b,hb,he⟩ := hX q
  refine ⟨a*b,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
  rw [map_mul,map_inv,map_mul,hg,he,← mul_assoc,mul_comm (_ * δ q),inv_mul_cancel_left]

end Pythagorean.Labels
