import Pythagorean.GenericDirection

/-!
# Avoiding the span of one or two integer vectors
-/

namespace Pythagorean.Faces

open Filter

variable {a b : Axis}

def dot₃ (i j k : ℤ) (a : Axis) := i*a 0 + j*a 1 + k*a 2

theorem dot₃_add (i j k : ℤ) (a b : Axis) :
    dot₃ i j k (a+b) = dot₃ i j k a + dot₃ i j k b := by
  simp only [dot₃,Pi.add_apply]
  ring

theorem dot₃_mul (i j k n : ℤ) (a : Axis) :
    dot₃ i j k (n • a) = n * dot₃ i j k a := by
  simp only [dot₃,Pi.smul_apply,smul_eq_mul]
  ring

theorem generic_pair (ha : a ≠ 0) : ∀ᶠ b in directions, Lin2 a b := by
  have he : ∃ i j k : ℤ, (i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) ∧ dot₃ i j k a = 0 := by
    by_cases h : a 0 = 0
    · exact ⟨1,0,0,Or.inl one_ne_zero,by simp [dot₃,h]⟩
    exact ⟨-a 1,a 0,0,Or.inr (Or.inl h),by unfold dot₃; ring⟩
  obtain ⟨i,j,k,h,h₁⟩ := he
  filter_upwards [directions_linear h] with b hb
  intro m n he
  have hm := congrArg (dot₃ i j k) he
  rw [dot₃_add,dot₃_mul,dot₃_mul,h₁,mul_zero,zero_add,
    show dot₃ i j k 0 = 0 by simp [dot₃]] at hm
  have hn := (mul_eq_zero.mp hm).resolve_right hb
  rw [hn,zero_smul,add_zero] at he
  refine ⟨?_,hn⟩
  by_contra h'
  apply ha
  funext l
  have ht := congrFun he l
  exact (mul_eq_zero.mp (show m * a l = 0 from ht)).resolve_left h'

theorem Lin2.minors (h : Lin2 a b) :
    a 1*b 2 - a 2*b 1 ≠ 0 ∨ a 2*b 0 - a 0*b 2 ≠ 0 ∨ a 0*b 1 - a 1*b 0 ≠ 0 := by
  by_contra! hn
  obtain ⟨h₀,h₁,h₂⟩ := hn
  apply h.left
  funext j
  have he : b j • a + (-a j) • b = 0 := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    have he (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases he i with rfl|rfl|rfl <;> rcases he j with rfl|rfl|rfl <;>
      first | ring1 | linear_combination h₀ | linear_combination -h₀ |
        linear_combination h₁ | linear_combination -h₁ |
        linear_combination h₂ | linear_combination -h₂
  exact neg_eq_zero.mp (h _ _ he).2

theorem Lin2.generic_triple (h : Lin2 a b) : ∀ᶠ c in directions, Lin3 a b c := by
  let i := a 1*b 2 - a 2*b 1
  let j := a 2*b 0 - a 0*b 2
  let k := a 0*b 1 - a 1*b 0
  have ha : dot₃ i j k a = 0 := by unfold dot₃ i j k; ring
  have hb : dot₃ i j k b = 0 := by unfold dot₃ i j k; ring
  filter_upwards [directions_linear h.minors] with c hc
  intro r s t he
  have ht := congrArg (dot₃ i j k) he
  rw [dot₃_add,dot₃_add,dot₃_mul,dot₃_mul,dot₃_mul,ha,hb,mul_zero,mul_zero,
    zero_add,zero_add,show dot₃ i j k 0 = 0 by simp [dot₃]] at ht
  have hz := (mul_eq_zero.mp ht).resolve_right hc
  rw [hz,zero_smul,add_zero] at he
  exact ⟨(h _ _ he).1,(h _ _ he).2,hz⟩

end Pythagorean.Faces

