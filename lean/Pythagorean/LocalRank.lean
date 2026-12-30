import Pythagorean.SmallRank
import Pythagorean.Separated

/-!
# A finite subgroup with arbitrarily small relative rank
-/

noncomputable section

namespace Pythagorean.Recovery

open Set Module Submodule

variable {H K V ι : Type} [CommGroup H] [Field K] [AddCommGroup V] [Module K V]
  {η : D →* H} {u : ι → Weights} {P : Ultrafilter ι} {E : Set Param}

def BoundedExponent (H : Type) [Group H] : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x : H, x^n = 1

theorem BoundedExponent.finite (h : BoundedExponent H) (s : Finset H) :
    Finite (Subgroup.closure (s : Set H)) := by
  obtain ⟨n,hn,he⟩ := h
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext (he x.val)⟩

def restrictFamily (L : Subgroup H) (f : H → V) : L → V := fun x => f x.val

abbrev localSpan (K : Type) [Field K] [Module K V] (L : Subgroup H) (f g h : H → V) :=
  span K (range (value (restrictFamily L f) (restrictFamily L g) (restrictFamily L h)))

theorem Diffuse.small (hd : Diffuse η u P) (he : ¬ Rare u P E)
    (hH : BoundedExponent H) (f g h : H → V)
    (hr : ∀ p ∈ E, ∀ x, ThreeWay K (f (x*η (legOne p))) (g (x*η (legTwo p))) (h x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Subgroup H, ∃ fl : Fintype L,
      (finrank K (localSpan K L f g h) : ℝ) < ε * (@Fintype.card L fl : ℝ) := by
  classical
  obtain ⟨t,n,ht,ht',hn⟩ := choose_rate (show 0 < ε/3 by positivity)
  obtain ⟨s,hs,hE,hs'⟩ := hd.select he n
  let B := (s.image fun p => η (legOne p)) ∪ (s.image fun p => η (legTwo p))
  let L := Subgroup.closure (B : Set H)
  let _ : Finite L := hH.finite B
  let _ : Fintype L := Fintype.ofFinite L
  let a : s → L := fun p =>
    ⟨_, Subgroup.subset_closure (show η (legOne p.val) ∈ B from
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ p.property))⟩
  let b : s → L := fun p =>
    ⟨_, Subgroup.subset_closure (show η (legTwo p.val) ∈ B from
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ p.property))⟩
  have hsep : Separated a b := by
    have hh := hs'.separated
    exact ⟨fun _ _ e => hh.first (congrArg Subtype.val e),
      fun _ _ e => hh.second (congrArg Subtype.val e),
      fun _ _ e => hh.ratio (congrArg Subtype.val e)⟩
  have h₀ (p : s) (x : L) : ThreeWay K (restrictFamily L f (x*a p))
      (restrictFamily L g (x*b p)) (restrictFamily L h x) :=
    hr _ (hE p.property) x.val
  refine ⟨L,inferInstance, (hsep.rank h₀ ht ht').trans_lt ?_⟩
  rw [Fintype.card_coe,hs]
  have hcard : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  nlinarith [mul_lt_mul_of_pos_right hn hcard]

end Pythagorean.Recovery
