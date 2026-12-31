import Pythagorean.EvaluationSquare

/-!
# Moving the coefficients of a normalized linear relation to the constants
-/

noncomputable section

namespace Pythagorean.Faces

open MvPolynomial Set

variable {k L E I J : Type} [Field k] [IsAlgClosed k] [Field L] [Field E]
  [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E] [Fintype J]

set_option maxHeartbeats 560000 in
theorem specialize_relation {x : I → E} (h : AlgebraicIndependent L x)
    (b : J → L) (z : J → E) (i : J) (hi : z i = 1)
    (hz : ∀ j, (aeval x : MvPolynomial I k →ₐ[k] E).toRingHom.IsIntegralElem (z j))
    (he : ∑ j, algebraMap L E (b j) * z j = 0) :
    ∃ c : J → k, c i = 1 ∧ ∑ j, b j * algebraMap k L (c j) = 0 := by
  let U := Algebra.adjoin L (range x)
  obtain ⟨f,g,hf,hg⟩ := evaluate_at_zero k h
  let V := integralClosure U E
  let e : MvPolynomial I k →+* E := (aeval x).toRingHom
  have ht (j) : IsIntegral U (z j) :=
    integral_through_map e (algebraMap U E) (RingHom.id E) f (fun p => (hf p).symm) (hz j)
  let v := fun j => (⟨z j,ht j⟩ : V)
  let a := (algebraMap U V).comp (algebraMap L U)
  have hin : Function.Injective (algebraMap V E) := fun _ _ h => Subtype.ext h
  have hv : ∑ j, a (b j) * v j = 0 := by
    apply hin
    rw [map_sum,map_zero]
    simp only [_root_.map_mul]
    exact he
  have hj : Function.Injective (algebraMap U V) := by
    intro y y' hy
    have he' := congrArg (algebraMap V E) hy
    exact Subtype.ext he'
  obtain ⟨P,hP,hq⟩ := specialize_ideal (S := V) g hj
  let q := Ideal.Quotient.mk P
  let l := q.comp a
  let t := l.comp (algebraMap k L)
  let r := (algebraMap U V).comp f
  have hu (j) : ∃ y : k, t y = q (v j) := by
    apply closed_root
    have hh : r.IsIntegralElem (v j) :=
      integral_in_subalgebra e (algebraMap V E) r hin
        (fun p => (hf p).symm) (x := v j) (hz j)
    refine integral_through_map r t q (eval (0 : I → k)) ?_ hh
    intro p
    change q (algebraMap U V (f p)) = _
    rw [show q (algebraMap U V (f p)) = q (algebraMap U V (algebraMap L U (g (f p))))
      from hq (f p),hg]
    rfl
  choose c hc using hu
  refine ⟨c, t.injective ?_, l.injective ?_⟩
  · rw [hc,show v i = 1 from Subtype.ext hi,map_one,map_one]
  have hn (j) : l (algebraMap k L (c j)) = q (v j) := hc j
  have hm := congrArg q hv
  rw [map_sum,map_zero] at hm ⊢
  simp only [_root_.map_mul,hn] at hm ⊢
  exact hm

end Pythagorean.Faces

