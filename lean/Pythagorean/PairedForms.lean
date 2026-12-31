import Pythagorean.FourProducts
import Pythagorean.LineSeparation

/-!
# Encoding the rotated equation as four products on eight lines
-/

noncomputable section

namespace Pythagorean.Gaussian

open Turn Commuting

abbrev Four := Bool × Bool
abbrev Eight := Four × Bool

def Separate {I : Type} (L : I → Lattice) :=
  ∀ i j, i ≠ j → det (L i) (L j) ≠ 0

def Inside {I : Type} (L : I → Lattice) (N : ℕ) (z : Lattice) :=
  ∀ i, 0 < dot (L i) z ∧ dot (L i) z ≤ 2*(N:ℤ)

variable {p q : ℕ} (t : Turn p) (u : Turn q)

def forms (j : Eight) : Lattice :=
  let i := slot j.1.2 j.2
  if j.1.1 then u.coeff i else t.coeff i

theorem independent (hne : p ≠ q) : Separate (forms t u) := by
  rintro ⟨⟨a,i⟩,j⟩ ⟨⟨b,k⟩,l⟩ h
  have hslot (he : a = b) : slot i j ≠ slot k l := by
    intro hs
    obtain ⟨h₁,h₂⟩ := slot_injective hs
    exact h (by rw [he,h₁,h₂])
  cases a <;> cases b
  · exact t.same_turn _ _ (hslot rfl)
  · exact t.distinct_turns u hne _ _
  · exact u.distinct_turns t (Ne.symm hne) _ _
  · exact u.same_turn _ _ (hslot rfl)

theorem inside_forms {N : ℕ} {z : Lattice} (h₁ : t.sector N z) (h₂ : u.sector N z) :
    Inside (forms t u) N z := by
  rintro ⟨⟨a,i⟩,j⟩
  cases a
  · simpa only [forms,t.linear,Bool.false_eq_true,if_false] using t.line_bounds h₁ (slot i j)
  · simpa only [forms,u.linear,if_true] using u.line_bounds h₂ (slot i j)

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (η : D →* Rˣ)

def label (L : Eight → Lattice) (i : Four) (z : Lattice) :=
  η (positive (dot (L (i,false)) z)) * η (positive (dot (L (i,true)) z))

def equation (L : Eight → Lattice) (c : Four → Rˣ) (v : Four → M) (z : Lattice) :=
  (∑ i, ((c i * label η L i z:Rˣ):R) • v i) = 0

def scalars (p q : ℕ) (η : D →* Rˣ) (i : Four) :=
  if i.1 then -(leg q η i.2) else leg p η i.2

theorem four_terms {v w : M} {z : Lattice} (h : t.legs η v w z = u.legs η v w z) :
    equation η (forms t u) (scalars p q η) (fun i => limb v w i.2) z := by
  let f := fun (b i : Bool) =>
    ((scalars p q η (b,i) * label η (forms t u) (b,i) z : Rˣ):R) • limb v w i
  have h₁ : ∑ i, f false i = t.legs η v w z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f,scalars,label,forms,Bool.false_eq_true,if_false,pairValue,input,linear]
  have h₂ : ∑ i, f true i = -u.legs η v w z := by
    rw [legs,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f,scalars,label,forms,if_true,pairValue,input,linear,neg_mul,Units.val_neg,neg_smul]
  unfold equation
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ i, f true i) + (∑ i, f false i) = 0
  rw [h₁,h₂,h,neg_add_cancel]

end Pythagorean.Gaussian

