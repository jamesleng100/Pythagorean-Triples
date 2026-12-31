import Pythagorean.MinimalSupport
import Pythagorean.ArithRelation

/-!
# A scalar equation from two samples

The three minors are compared directly on the original module. This
avoids choosing a residue functional on a localized module.
-/

noncomputable section

namespace Pythagorean.Commuting

open Set

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {x z t : M} {a b c d : R}

theorem difference (h : a • x + b • z + t = 0) (k : c • x + d • z + t = 0) :
    (a-c) • x = (d-b) • z := by
  rw [sub_smul,sub_smul,sub_eq_sub_iff_add_eq_add,add_comm (d • z)]
  exact (eq_neg_of_add_eq_zero_left h).trans (eq_neg_of_add_eq_zero_left k).symm

theorem minor (h : a • x + b • z + t = 0) (k : c • x + d • z + t = 0) :
    (c*b-a*d) • x = (d-b) • t := by
  have hp := congrArg (b • ·) k
  have hq := congrArg (d • ·) h
  simp only [smul_add,smul_zero,← mul_smul] at hp hq
  rw [mul_comm b c] at hp
  rw [mul_comm d a,mul_comm d b] at hq
  rw [sub_smul,sub_smul,sub_eq_sub_iff_add_eq_add]
  have he : (c*b) • x + b • t + (b*d) • z = (d • t + (a*d) • x) + (b*d) • z := by
    rw [add_right_comm,hp,add_comm (d • t),add_right_comm,hq]
  exact add_right_cancel he

theorem eliminate {A B C : R} (h : a • x + b • z + t = 0)
    (hz : A • z = B • x) (ht : A • t = C • x) :
    (A*a + B*b + C) • x = 0 := by
  rw [add_smul,add_smul,mul_comm B b,mul_smul,mul_smul,← hz,← ht,smul_comm b A,
    ← smul_add,← smul_add,h,smul_zero]

def lhs (g : D → Rˣ) (p : Param) : R := g (legOne p)
def rhs (g : D → Rˣ) (p : Param) : R := g (legTwo p)

structure Evidence (g : D → Rˣ) (I : Ideal R) (E : Set Param) (x z t : M) : Prop where
  first : Common I x
  second : Common I z
  third : Common I t
  holds : ∀ p ∈ E, lhs g p • x + rhs g p • z + t = 0

variable {g : D → Rˣ} {I J : Ideal R} {E : Set Param}

theorem Evidence.row (h : Evidence g I E x z t) (hJ : J ∈ I.minimalPrimes)
    {p q : Param} (hp : p ∈ E) (hq : q ∈ E) (hne : lhs g p - lhs g q ∉ J) :
    ∃ A B C : R, A ∉ J ∧ B ∉ J ∧ C ∉ J ∧
      ∀ r ∈ E, A * lhs g r + B * rhs g r + C ∈ I := by
  have hz := (difference (h.holds p hp) (h.holds q hq)).symm
  have ht := (minor (h.holds p hp) (h.holds q hq)).symm
  have ha := mt (compare_values h.second h.first hJ hz).mp hne
  have hc := mt (compare_values h.third h.first hJ ht).mpr ha
  exact ⟨_,_,_,ha,hne,hc,fun r hr =>
    (h.first.iff_zero _).mpr (eliminate (h.holds r hr) hz ht)⟩

end Pythagorean.Commuting

