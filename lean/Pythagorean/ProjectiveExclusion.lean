import Pythagorean.DimensionComparison
import Pythagorean.LineOrbit

/-!
# Excluding projective relations on an infinite nondegenerate quotient

These two assumptions on the weights express the bounded-exponent
quotient and finite conditional-uniformity estimates.
-/

noncomputable section

namespace Pythagorean.Recovery

open Set Filter

variable {H K V ι : Type} [CommGroup H] [Field K] [AddCommGroup V] [Module K V]
  {u : ι → Weights} {P : Ultrafilter ι} {η : D →* H} {x z t : V}

def DiffuseQuotients (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {G : Type} [CommGroup G] [Infinite G] (ξ : D →* G),
    Function.Surjective ξ → BoundedExponent G → Diffuse ξ u P

theorem BoundedExponent.quotient (h : BoundedExponent H) (J : Subgroup H) :
    BoundedExponent (H ⧸ J) := by
  obtain ⟨n,hn,he⟩ := h
  refine ⟨n,hn,?_⟩
  intro y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective J y
  rw [← map_pow,he,map_one]

namespace ProjectiveAction

variable (S : ProjectiveAction H K V)

theorem same_line {p : Param} (hp : p ∈ S.event η 0 z t) :
    SameLine K (S.T (η (legTwo p)) z) t := by
  obtain ⟨a,b,c,_,hb,hc,he⟩ := hp
  rw [map_zero,smul_zero,zero_add] at he
  refine ⟨b⁻¹ * (-c),mul_ne_zero (inv_ne_zero hb) (neg_ne_zero.mpr hc),?_⟩
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left he,inv_smul_smul₀ hb]

variable [Infinite H]

theorem rare_zero (hη : Function.Surjective η) (hh : BoundedExponent H)
    (hd : DiffuseQuotients u P) (hz : z ≠ 0) :
    Rare u P (S.event η 0 z t) := by
  by_cases hs : (S.event η 0 z t).Nonempty
  · obtain ⟨p,hp⟩ := hs
    let J := S.lineStab z
    have : Infinite (H ⧸ J) := S.line_infinite hz
    let π := QuotientGroup.mk' J
    let ξ := π.comp η
    have ho : Function.Surjective ξ := (QuotientGroup.mk'_surjective J).comp hη
    apply ((hd ξ ho (hh.quotient J)).second (ξ (legTwo p))).mono
    intro j hj
    exact S.line_coset ((S.same_line hj).trans (S.same_line hp).symm)
  · exact (Rare.empty u P).mono fun p hp => (hs ⟨p,hp⟩).elim

theorem exclusion [Infinite K] (hη : Function.Surjective η) (hh : BoundedExponent H)
    (hd : DiffuseQuotients u P) (hu : UniformQuotients u P)
    (hn : x ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) : Rare u P (S.event η x z t) := by
  by_cases hx : x = 0
  · subst x
    by_cases hz : z = 0
    · subst z
      have ht : t ≠ 0 := by tauto
      apply (Rare.empty u P).mono
      rintro p ⟨a,b,c,_,_,hc,he⟩
      rw [map_zero,map_zero,smul_zero,smul_zero,zero_add,zero_add] at he
      exact (smul_ne_zero hc ht he).elim
    · exact S.rare_zero hη hh hd hz
  · exact S.rare hη hh (hd η hη hh) hu hx

end ProjectiveAction

end Pythagorean.Recovery
