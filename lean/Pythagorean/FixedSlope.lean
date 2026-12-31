import Pythagorean.SquareWeight
import Pythagorean.DefectAtoms

/-!
# Alignment except on a fixed slope

When the normalized coefficients are fixed, a failure of alignment
specifies a unique first ratio.
-/

noncomputable section

namespace Pythagorean.Commuting

open Set

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι} {E : Set Param}

theorem first_rare (ht : RotationTest u P) (q : D) :
    Rare u P {p | legOne p = q} := by
  by_contra h
  have h₁ : CompactTest u P legOne := ht.first
  have hf := h₁.hom_atom (MonoidHom.id D) q h
  have hi : (univ : Set D).Finite := by simpa using hf
  let a := fun n : ℕ => posNat (n+1)
  have ha : Function.Injective a := by
    intro i j he
    have hh := congrArg Subtype.val he
    unfold a at hh
    rw [posNat_val (Nat.succ_pos _),posNat_val (Nat.succ_pos _)] at hh
    exact Nat.succ.inj (by exact_mod_cast hh)
  exact (Set.infinite_range_of_injective ha) (hi.subset (subset_univ _))

theorem rare_slope (ht : RotationTest u P)
    (h : ∀ p ∈ E, ∀ r ∈ E, legOne p = legOne r) : Rare u P E := by
  by_cases he : E.Nonempty
  · obtain ⟨p,hp⟩ := he
    exact (first_rare ht (legOne p)).mono fun r hr => h r hr p hp
  exact (Rare.empty u P).mono fun p hp => (he ⟨p,hp⟩).elim

variable {K R M : Type} [Field K] [CommRing R] [Algebra K R] {w : D →* Kˣ}

theorem SquareLaw.over (hw : SquareLaw w) (p : Param) :
    lhs (scalar R w) p + rhs (scalar R w) p = 1 := by
  change algebraMap K R (lhs w p) + algebraMap K R (rhs w p) = 1
  rw [← map_add,hw.identity,map_one]

theorem two_scaled {a b c s t s' t' : R} (h : s+t = 1) (h' : s'+t' = 1)
    (he : a*s+b*t+c = 0) (he' : a*s'+b*t'+c = 0) :
    (a-b)*(s-s') = 0 := by
  linear_combination he - he' - b*h + b*h'

theorem SquareLaw.separate_over [Nontrivial R] (hw : SquareLaw w)
    {p r : Param} (h : lhs (scalar R w) p = lhs (scalar R w) r) : legOne p = legOne r := by
  apply hw.separate
  exact Units.ext ((algebraMap K R).injective h)

theorem slope_aligned [IsDomain R] (hw : SquareLaw w) (ht : RotationTest u P)
    {a b c : R} (he : ∀ p ∈ E, a * lhs (scalar R w) p + b * rhs (scalar R w) p + c = 0)
    (hn : ¬ Rare u P E) : a = -c ∧ b = -c := by
  have hab : a = b := by
    by_contra h
    apply hn
    refine rare_slope ht fun p hp r hr => hw.separate_over (R := R) ?_
    have hh := two_scaled (hw.over p) (hw.over r) (he p hp) (he r hr)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h))
  obtain ⟨p,hp⟩ : E.Nonempty := by
    by_contra h
    exact hn ((Rare.empty u P).mono fun p hp => (h ⟨p,hp⟩).elim)
  have hh := he p hp
  rw [hab,← mul_add,hw.over,mul_one] at hh
  have hb := eq_neg_of_add_eq_zero_left hh
  exact ⟨hab.trans hb,hb⟩

end Pythagorean.Commuting

