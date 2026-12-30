import Pythagorean.CharacterCount
import Pythagorean.ProjectiveRows
import Pythagorean.LocalRank
import Pythagorean.FibreSpread

/-!
# Comparing the two dimension bounds for a scalar projective action
-/

noncomputable section

namespace Pythagorean.Recovery.ProjectiveAction

open Module Set Submodule Filter

variable {H K V ι : Type} [CommGroup H] [Field K] [Infinite K]
  [AddCommGroup V] [Module K V] {η : D →* H} (S : ProjectiveAction H K V)
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : V}

abbrev track (v : V) : H → V := fun d => S.T d v

abbrev block (L : Subgroup H) (x z t : V) :=
  localSpan K L (S.track x) (S.track z) (S.track t)

def restriction (L : Subgroup H) (η : D →* H) : D →* S.Image L :=
  (S.restrict L).rangeRestrict.comp η

omit [Infinite K] in
theorem restriction_onto (L : Subgroup H) (hη : Function.Surjective η) :
    Function.Surjective (S.restriction L η) := by
  rintro ⟨χ,y,hy⟩
  obtain ⟨q,rfl⟩ := hη y
  exact ⟨q,Subtype.ext hy⟩

theorem lower (L : Subgroup H) [Fintype L] [Fintype (S.Image L)] {ε : ℝ}
    (hx : x ≠ 0) (hε : 0 < ε)
    (hl : LargeSlice (fun p => S.restriction L η (legOne p))
      (fun p => S.restriction L η (legTwo p)) (S.event η x z t) ε) :
    ε * Fintype.card L ≤ 2 * (finrank K (S.block L x z t) : ℝ) := by
  classical
  obtain ⟨y,X,hX,hm⟩ := hl
  choose p hp ha hb using fun i : X => hm i.val i.2
  obtain ⟨f,hf⟩ := simultaneous_dual (K := K) Finset.univ (fun d : L => S.T d.val x)
    (fun i _ he => hx ((S.T i.val).injective (he.trans (map_zero _).symm)))
  let W := S.block L x z t
  let v : L → W := fun d => ⟨S.T d.val z,subset_span
    ⟨Sum.inr (Sum.inl d),rfl⟩⟩
  let w : L → W := fun d => ⟨S.T d.val t,subset_span
    ⟨Sum.inr (Sum.inr d),rfl⟩⟩
  let χ : X → L →* K := fun i => forgetUnits i.val.val
  let s : L → K := fun d => (f (S.T d.val x))⁻¹
  let r : L → K := fun d => (y.val d : K) * s d
  have hi : Function.Injective χ := fun _ _ e =>
    Subtype.ext (Subtype.ext (forgetUnits_injective e))
  have hh (i : X) : ∃ g : Dual K W × Dual K W, ∀ d, χ i d =
      g.1 (v d) * r d + g.2 (w d) * s d := by
    obtain ⟨g,j,he⟩ := S.rows_at (hp i) f
    refine ⟨(g.comp W.subtype,j.comp W.subtype),?_⟩
    intro d
    have h₀ := he d.val (hf d (Finset.mem_univ d))
    have h₁ : S.β (η (legOne (p i))) d.val = i.val.val d :=
      congrArg (fun c : S.Image L => c.val d) (ha i)
    have h₂ : S.β (η (legTwo (p i))) d.val = y.val d :=
      congrArg (fun c : S.Image L => c.val d) (hb i)
    rw [h₁,h₂] at h₀
    exact h₀
  have : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range
    (value (restrictFamily L (S.track x)) (restrictFamily L (S.track z)) (restrictFamily L (S.track t))))
  have hi' := large_rank v w r s χ hi hh
  rw [Fintype.card_coe] at hi'
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (S.card_image L)) hε.le)
    (hX.trans ?_)
  exact_mod_cast hi'

theorem rare (hη : Function.Surjective η) (hh : BoundedExponent H)
    (hd : Diffuse η u P) (hu : UniformQuotients u P) (hx : x ≠ 0) :
    Rare u P (S.event η x z t) := by
  by_contra he
  obtain ⟨ε,hε,h⟩ := hu.slices he
  obtain ⟨L,fl,hL⟩ := hd.small he hh (S.track x) (S.track z) (S.track t)
    (fun _ hp => S.recover hp) (show 0 < ε / 2 by positivity)
  let _ : Fintype L := fl
  have : Finite (S.Image L) := S.finite_image L
  let _ : Fintype (S.Image L) := Fintype.ofFinite _
  have hw := S.lower L hx hε (h _ (S.restriction_onto L hη))
  change (finrank K (S.block L x z t) : ℝ) < _ at hL
  linarith

end Pythagorean.Recovery.ProjectiveAction
