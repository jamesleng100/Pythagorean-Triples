import Pythagorean.PrincipalMass

/-!
# Comparing Boolean combinations of cosets

Cost records a bound on the error multiplier. It is stable under
restriction by any further coset. This makes costs multiplicative
for intersections.
-/

noncomputable section

namespace Pythagorean.Principal

open Set

variable {G : Type} [CommGroup G] {A B : Set G} {μ ν : Mass G} {ε a b : ℝ}

theorem Cosetal.inter (ha : Cosetal A) (hb : Cosetal B) : Cosetal (A ∩ B) :=
  fun x hx y hy z hz => ⟨ha x hx.1 y hy.1 z hz.1,hb x hx.2 y hy.2 z hz.2⟩

def Near (μ ν : Mass G) (ε : ℝ) :=
  ∀ A, Cosetal A → |μ A - ν A| ≤ ε

def Control (a : ℝ) (E : Set G) :=
  ∀ ⦃μ ν : Mass G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → Near μ ν ε →
    Near (μ.restrict E) (ν.restrict E) (a*ε)

theorem Near.test (h : Near μ ν ε) : |μ univ - ν univ| ≤ ε :=
  h _ (fun _ _ _ _ _ _ => mem_univ _)

theorem Control.event (ha : Control a A) (he : 0 ≤ ε) (h : Near μ ν ε) :
    |μ A - ν A| ≤ a * ε := by
  have ht := (ha he h).test
  change |μ (univ ∩ A) - ν (univ ∩ A)| ≤ _ at ht
  rwa [univ_inter] at ht

theorem Control.coset (h : Cosetal A) : Control 1 A := by
  intro μ ν ε _ hn C hc
  rw [one_mul]
  exact hn _ (hc.inter h)

theorem Control.enlarge (h : Control a A) (hab : a ≤ b) : Control b A :=
  by
    intro μ ν ε he hn C hc
    exact (h he hn C hc).trans (mul_le_mul_of_nonneg_right hab he)

theorem Control.compl (ha : Control a A) : Control (a+1) Aᶜ := by
  intro μ ν ε he hn C hc
  have h₁ := abs_le.mp (hn C hc)
  have h₂ : |μ (C ∩ A) - ν (C ∩ A)| ≤ a*ε := ha he hn C hc
  have h₃ := abs_le.mp h₂
  change |μ (C \ A) - ν (C \ A)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h₁,h₃,μ.split C A,ν.split C A]

theorem Control.inter (ha : Control a A) (hb : Control b B) (ha' : 0 ≤ a) :
    Control (b*a) (A ∩ B) := by
  intro μ ν ε he hn C hc
  have hh := hb (mul_nonneg ha' he) (ha he hn) C hc
  change |μ ((C ∩ B) ∩ A) - ν ((C ∩ B) ∩ A)| ≤ b*(a*ε) at hh
  rw [inter_assoc,inter_comm B A,← mul_assoc] at hh
  exact hh

theorem Control.union (ha : Control a A) (hb : Control b B) (ha' : 0 ≤ a) :
    Control ((b+1)*(a+1)+1) (A ∪ B) := by
  rw [← compl_compl (A ∪ B),compl_union]
  exact (ha.compl.inter hb.compl (by positivity)).compl

end Pythagorean.Principal

