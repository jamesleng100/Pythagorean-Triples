import Pythagorean.DriftInterval
import Pythagorean.CubeRemain

/-!
# Bounding the retained strip intersections by class prefix sums
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Cube Signal Finset
open scoped Classical

variable {N H Q : ℕ} {a : Lattice} {α : ℝ}

def error (N : ℕ) (χ : Phase) (c : ZMod Q → ℂ) (x : ℤ) :=
  (clip (2*N) χ x - c x * clip (2*N) 1 x) / 2

theorem error_bound (N : ℕ) (χ : Phase) {c : ZMod Q → ℂ} (hc : ∀ a, ‖c a‖ ≤ 1) (x : ℤ) :
    ‖error N χ c x‖ ≤ 1 := by
  rw [error,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  refine div_le_one_of_le₀ ((norm_sub_le _ _).trans ?_) (by norm_num)
  rw [norm_mul,show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (clip_bound _ _ _) (mul_le_one₀ (hc _) (norm_nonneg _) (clip_bound _ _ _))

def PrefixBound (χ : Phase) (c : ZMod Q → ℂ) (N : ℕ) (α : ℝ) :=
  ∀ a : Fin Q, ∀ m ≤ 2*N, ‖partialSum (centeredClass χ (c a.val) Q a) m‖ ≤ α

theorem horizontal (ha : a.1 ≠ 0) (hH : 0 < H) (t : ℤ)
    {P : ℤ → Prop} (hP : Chain H P) (χ : Phase) (c : ZMod (a.1.natAbs*H) → ℂ)
    (hb : PrefixBound χ c N α) :
    ‖∑ x ∈ Icc (-(N:ℤ)) N, if P x then error N χ c (dot a (x,t)) else 0‖ ≤
      (↑(a.1.natAbs*H:ℕ):ℝ) * α := by
  let U := fun x => 0 < dot a (x,t) ∧ dot a (x,t) ≤ 2*(N:ℤ)
  let s := (Icc (-(N:ℤ)) N).filter (fun x => P x ∧ U x)
  have hs : Chain H (fun x => x ∈ s) := by
    have hu : Chain H U := by
      intro x y z hx hz hm _
      have h := line_mid a t hm
      unfold U at *
      unfold Mid at h
      omega
    intro x y z hx hz hm he
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hx
    obtain ⟨h₄,h₅,h₆⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_Icc.mpr (Chain.interval H _ _ x y z (mem_Icc.mp h₁)
      (mem_Icc.mp h₄) hm he),hP x y z h₂ h₅ hm he,hu x y z h₃ h₆ hm he⟩
  have hp (x) (hx : x ∈ s) : 0 < dot a (x,t) := (mem_filter.mp hx).2.2.1
  have hN : s.image (valAt a t) ⊆ Icc 1 (2*N) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,h₁,h₂⟩ := mem_filter.mp hx
    rw [mem_Icc,valAt]
    omega
  have he : (∑ x ∈ Icc (-(N:ℤ)) N, if P x then error N χ c (dot a (x,t)) else 0) =
      (∑ n ∈ s.image (valAt a t), residual χ c n)/2 := by
    rw [sum_image (line_injective ha hp),sum_div]
    unfold s
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : P x
    · by_cases hh : U x
      · have ht : ((dot a (x,t)).toNat : ZMod (a.1.natAbs*H)) = dot a (x,t) := by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg hh.1.le]
        simp only [hx,if_true,true_and,if_pos hh,error,clip,Nat.cast_mul,Nat.cast_ofNat,
          if_pos (show 0 < dot a (x,t) ∧ dot a (x,t) ≤ 2*(N:ℤ) from hh),
          MonoidHom.one_apply,Circle.coe_one,mul_one,residual,phaseAt,valAt,positive,ht]
      unfold U at hh ⊢
      simp [hx,hh,error,clip]
    simp [hx]
  have hQ := Nat.mul_pos (Int.natAbs_pos.mpr ha) hH
  have hh := interval_bound hQ (image_consecutive ha hp hs) hN χ c hb
  rw [he,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [hh]

theorem restricted_bound {L : Eight → Lattice} {i : Eight} (ha : (L i).1 ≠ 0)
    (hH : 0 < H) {u : Eight → ℤ → Prop} (hu : ∀ j, j ≠ i → Chain H (u j))
    {A : Bool → ℤ → Prop} (hA : Chain H (A false)) (χ : Phase)
    (c : ZMod ((L i).1.natAbs*H) → ℂ) (hb : PrefixBound χ c N α) :
    ‖restricted L N i u (error N χ c) (fun b => indicator (A b))‖ ≤
      (↑(2*N+1:ℕ):ℝ) * ((↑((L i).1.natAbs*H:ℕ):ℝ)*α) := by
  let s := Icc (-(N:ℤ)) N
  let P := fun t x => A false x ∧ ∀ j, j ≠ i → u j (dot (L j) (x,t))
  have hP (t) : Chain H (P t) := by
    intro x y z hx hz hm he
    exact ⟨hA _ _ _ hx.1 hz.1 hm he,fun j hj =>
      (hu j hj).line (L j) t x y z (hx.2 _ hj) (hz.2 _ hj) hm he⟩
  let g := fun t x => @ite ℂ (P t x) (Classical.propDecidable _) (error N χ c (dot (L i) (x,t))) 0
  have he : restricted L N i u (error N χ c) (fun b => indicator (A b)) =
      ∑ t ∈ s, indicator (A true) t * ∑ x ∈ s, g t x := by
    rw [restricted,Cube.region,sum_filter,Gaussian.box,sum_product,sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Fintype.prod_bool,axes,Bool.false_eq_true,if_false,if_true,dot,one_mul,
      zero_mul,add_zero,zero_add,g,P,indicator]
    by_cases he : ∀ j, j ≠ i → u j (dot (L j) (x,t)) <;>
      by_cases hx : A false x <;> simp only [dot] at he <;> simp [he,hx,mul_comm]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g := fun _ => (↑((L i).1.natAbs*H:ℕ):ℝ)*α) ?_).trans_eq ?_)
  · intro t _
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (indicator_bound _ _)).trans ?_
    simpa only [g,s] using! horizontal ha hH t (hP t) χ c hb
  have hc : s.card = 2*N+1 := by rw [show s = Icc (-(N:ℤ)) N from rfl,Int.card_Icc]; omega
  rw [sum_const,nsmul_eq_mul,hc]

end Pythagorean.Drift

