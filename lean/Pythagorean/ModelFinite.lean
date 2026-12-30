import Pythagorean.ProjectiveQuotient
import Pythagorean.ScalarExtension
import Pythagorean.ProjectiveExclusion

/-!
# Finite scalar quotient for an active projective equation
-/

noncomputable section

namespace Pythagorean.Projective.Model

open Recovery

variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] (S : Model K V)
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : V}

def equation (x z t : V) : Set Param :=
  {p | S.U (legOne p) x + S.U (legTwo p) z + t = 0}

theorem finite_of_infinite [Infinite K] (hd : DiffuseQuotients u P)
    (hu : UniformQuotients u P) (hn : x ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0)
    (hs : ¬ Rare u P (S.equation x z t)) : Finite (D ⧸ S.J) := by
  have : Nontrivial V := by
    rcases hn with h | h | h <;> exact ⟨_,_,h⟩
  by_contra! hi
  apply hs
  apply (S.action.exclusion (QuotientGroup.mk'_surjective S.J) S.bounded_quotient hd hu hn).mono
  intro p hp
  obtain ⟨a,ha⟩ := S.section_prop (legOne p)
  obtain ⟨b,hb⟩ := S.section_prop (legTwo p)
  change S.U (legOne p) x + S.U (legTwo p) z + t = 0 at hp
  rw [ha,hb] at hp
  exact ⟨a,b,1,a.ne_zero,b.ne_zero,one_ne_zero,by rw [one_smul]; exact hp⟩

theorem finite (hd : DiffuseQuotients u P) (hu : UniformQuotients u P)
    (hn : x ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) (hs : ¬ Rare u P (S.equation x z t)) :
    Finite (D ⧸ S.J) := by
  let L := AlgebraicClosure K
  let i := includeVector K L V
  have hi : Function.Injective i := includeVector_injective L
  have h₀ (v) (h : v ≠ 0) : i v ≠ 0 := fun he => h (hi (he.trans (map_zero i).symm))
  have hn' : i x ≠ 0 ∨ i z ≠ 0 ∨ i t ≠ 0 := hn.imp (h₀ x) (Or.imp (h₀ z) (h₀ t))
  have hs' : ¬ Rare u P ((S.extend L).equation (i x) (i z) (i t)) := by
    intro h
    apply hs
    apply h.mono
    intro p hp
    change S.U (legOne p) x + S.U (legTwo p) z + t = 0 at hp
    have hh := congrArg i hp
    rw [map_add,map_add,map_zero] at hh
    exact hh
  have : Finite (D ⧸ (S.extend L).J) := (S.extend L).finite_of_infinite hd hu hn' hs'
  let f := fun a => (S.extend L).η (S.sectionOf a)
  have hf : Function.Injective f := by
    intro a b he
    have h := S.extend_equiv L (S.sectionOf a) (S.sectionOf b) he
    rwa [S.section_eq,S.section_eq] at h
  exact Finite.of_injective _ hf

end Pythagorean.Projective.Model
