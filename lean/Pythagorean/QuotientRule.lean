import Pythagorean.LinearDifferential

/-!
# Extending a product rule from an algebra to its fraction field
-/

noncomputable section

namespace Pythagorean.Faces

variable {E : Type} [Field E] {R : Subring E} {F : Subfield E}
    {g : E →+ E}

def HasProductRule (R : Subring E) (g : E →+ E) :=
  ∀ x ∈ R, ∀ y ∈ R, g (x*y) = g x * y + x * g y

theorem consistent_quotient (hg : HasProductRule R g) {x b : E}
    (hb : b ∈ R) (hn : b ≠ 0) (hx : b*x ∈ R) :
    ∃ t : E, ∀ a ∈ R, a*x ∈ R → g (a*x) = g a*x + a*t := by
  refine ⟨(g (b*x) - g b*x)/b,?_⟩
  intro a ha ha'
  have hh := congrArg g (mul_left_comm b a x)
  rw [hg _ hb _ ha',hg _ ha _ hx] at hh
  apply mul_left_cancel₀ hn
  rw [mul_add b,mul_left_comm b a, mul_div_cancel₀ _ hn]
  linear_combination hh

theorem quotient_rule (hg : HasProductRule R g)
    (hd : ∀ x ∈ F, ∃ b ∈ R, b ≠ (0:E) ∧ b*x ∈ R) :
    ∃ d : E → E, DifferentialOn F d ∧ ∀ x ∈ F, x ∈ R → d x = g x := by
  classical
  have hs : ∀ x ∈ F, ∃ t : E, ∀ a ∈ R, a*x ∈ R → g (a*x) = g a*x + a*t := by
    intro x hx
    obtain ⟨b,hb,hn,ht⟩ := hd _ hx
    exact consistent_quotient hg hb hn ht
  choose! d h using hs
  have ho : g 1 = 0 := by
    have hh := hg 1 R.one_mem 1 R.one_mem
    rw [one_mul,mul_one,one_mul] at hh
    exact add_eq_left.mp hh.symm
  refine ⟨d,⟨?_,?_⟩,?_⟩
  · intro x y hx hy
    obtain ⟨a,ha,hn,ha'⟩ := hd _ hx
    obtain ⟨b,hb,hm,hb'⟩ := hd _ hy
    have hab := R.mul_mem ha hb
    have hl : a*b*x ∈ R := by rw [mul_comm a,mul_assoc]; exact R.mul_mem hb ha'
    have hr : a*b*y ∈ R := by rw [mul_assoc]; exact R.mul_mem ha hb'
    have ht : a*b*(x+y) ∈ R := by rw [mul_add]; exact R.add_mem hl hr
    have he := h _ (F.add_mem hx hy) _ hab ht
    rw [mul_add,map_add,h _ hx _ hab hl,h _ hy _ hab hr] at he
    apply mul_left_cancel₀ (mul_ne_zero hn hm)
    linear_combination -he
  · intro x y hx hy
    obtain ⟨a,ha,hn,ha'⟩ := hd _ hx
    obtain ⟨b,hb,hm,hb'⟩ := hd _ hy
    have hab := R.mul_mem ha hb
    have ht : a*b*(x*y) ∈ R := by rw [mul_mul_mul_comm]; exact R.mul_mem ha' hb'
    have he := h _ (F.mul_mem hx hy) _ hab ht
    rw [mul_mul_mul_comm, hg _ ha' _ hb',hg _ ha _ hb,h _ hx _ ha ha',h _ hy _ hb hb'] at he
    apply mul_left_cancel₀ (mul_ne_zero hn hm)
    linear_combination -he
  intro x hx hx'
  have he := h _ hx 1 R.one_mem (by simpa using hx')
  simpa only [one_mul,ho,zero_mul,zero_add] using he.symm

end Pythagorean.Faces

