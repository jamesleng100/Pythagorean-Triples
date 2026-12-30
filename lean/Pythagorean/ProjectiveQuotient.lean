import Pythagorean.Bicharacter
import Pythagorean.Radical
import Pythagorean.ProjectiveAction

/-!
# Choosing projective operators on the scalar quotient
-/

noncomputable section

namespace Pythagorean.Projective.Model

open Bicharacter

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (S : Model K V)

def sectionOf (x : D ⧸ S.J) := (QuotientGroup.mk'_surjective S.J x).choose

theorem section_eq (x : D ⧸ S.J) : S.η (S.sectionOf x) = x :=
  (QuotientGroup.mk'_surjective S.J x).choose_spec

def family : Family (D ⧸ S.J) K V where
  T x := S.U (S.sectionOf x)
  mul g j := by
    refine (S.mul _ _).trans ((S.equiv _ _).mp ?_)
    rw [map_mul,S.section_eq,S.section_eq,S.section_eq]

theorem section_prop (q : D) : Proportional (S.U q) (S.family.T (S.η q)) :=
  (S.equiv _ _).mp (S.section_eq (S.η q)).symm

variable [Nontrivial V]

theorem separates (x y : D ⧸ S.J) (hn : x ≠ y) :
    ∃ a, character S.family a x ≠ character S.family a y := by
  by_contra! he
  let q := S.sectionOf (x/y)
  have hq : S.η q = x/y := S.section_eq _
  have h : Proportional (S.U q) 1 := by
    apply S.radical
    intro r
    apply (S.section_prop q).transfer_commute (S.section_prop r)
    have hh : β S.family (S.η r) (S.η q) = 1 := by
      change character S.family (S.η r) (S.η q) = 1
      rw [hq,map_div,he,div_self']
    have h₀ := law S.family (S.η r) (S.η q)
    rw [hh] at h₀
    apply LinearEquiv.ext
    intro v
    rw [h₀ v,Units.val_one,one_smul]
  exact hn (div_eq_one.mp (hq.symm.trans ((S.kernel q).mpr h)))

def action : Recovery.ProjectiveAction (D ⧸ S.J) K V where
  T := S.family.T
  β := character S.family
  mul g j := by
    obtain ⟨a,ha⟩ := S.family.mul g j
    exact ⟨a,a.ne_zero,ha⟩
  commute g j := law S.family j g
  separates := S.separates

end Pythagorean.Projective.Model
