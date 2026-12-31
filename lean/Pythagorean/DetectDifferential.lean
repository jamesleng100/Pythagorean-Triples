import Pythagorean.HeightOne
import Pythagorean.AmbientDifferential

/-!
# The kernel criterion for p-th powers

If x is missing from a field containing all p-th powers, some derivation
killing that field takes x to one. Over a maximal such field the minimal
polynomial has derivative zero, so formal differentiation descends.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Polynomial

variable {E : Type} [Field E] {K L A : Subfield E} {x : E}
    {p : ℕ} [Fact p.Prime] [CharP E p]

theorem derivative_respects (hx : x ∉ K) (hp : x^p ∈ K) {f g : Polynomial K}
    (h : aeval x f = aeval x g) :
    aeval x (derivative f) = aeval x (derivative g) := by
  have he : aeval x (f-g) = 0 := by rw [map_sub,h,sub_self]
  have hm : derivative (minpoly K x) = 0 := by
    rw [height_one_minpoly hx hp,map_sub,derivative_X_pow,CharP.cast_eq_zero K p,
      map_zero,zero_mul,derivative_C,sub_zero]
  obtain ⟨q,hq⟩ := minpoly.dvd K x he
  rw [← sub_eq_zero,← map_sub,← map_sub,hq,derivative_mul,hm,zero_mul,zero_add,
    map_mul,minpoly.aeval,zero_mul]

theorem simple_differential (hx : x ∉ K) (hp : x^p ∈ K) :
    ∃ f : E → E, DifferentialOn (hull K {x}) f ∧ Kills K f ∧ f x = 1 := by
  classical
  have he : ∀ y ∈ hull K {x}, ∃ g : Polynomial K, aeval x g = y := by
    intro y hy
    change y ∈ (IntermediateField.adjoin K {x}).toSubalgebra at hy
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (height_one_integral hp).isAlgebraic,Algebra.adjoin_singleton_eq_range_aeval] at hy
    exact hy
  have representations := he
  choose! g hg using representations
  let f := fun y => aeval x (derivative (g y))
  have hv (q : Polynomial K) : f (aeval x q) = aeval x (derivative q) := by
    have ht : aeval x q ∈ (IntermediateField.adjoin K {x}).toSubalgebra := by
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (height_one_integral hp).isAlgebraic,Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨q,rfl⟩
    exact derivative_respects hx hp (hg _ ht)
  refine ⟨f,⟨?_,?_⟩,?_,?_⟩
  · intro y z hy hz
    obtain ⟨a,rfl⟩ := he y hy
    obtain ⟨b,rfl⟩ := he z hz
    rw [← map_add,hv,hv,hv,map_add,map_add]
  · intro y z hy hz
    obtain ⟨a,rfl⟩ := he y hy
    obtain ⟨b,rfl⟩ := he z hz
    rw [← map_mul,hv,hv,hv,derivative_mul,map_add,map_mul,map_mul]
  · intro y hy
    have ht := hv (C (⟨y,hy⟩ : K))
    rw [aeval_C,derivative_C,map_zero] at ht
    exact ht
  simpa only [aeval_X,derivative_X,map_one] using hv X

theorem detect_differential (hl : L ≤ A) (hp : powered p 1 A ≤ L)
    (ha : x ∈ A) (hx : x ∉ L) :
    ∃ f : E → E, DifferentialOn A f ∧ Kills L f ∧ f x = 1 := by
  obtain ⟨K,hk,_,hx',ht,he⟩ := height_one_simple hl hp ha hx
  obtain ⟨f,hf,h₁,h₂⟩ := simple_differential hx' ht
  exact ⟨f,he.symm ▸ hf,h₁.mono hk,h₂⟩

theorem diff_criterion (hl : L ≤ A) (hp : powered p 1 A ≤ L)
    (ha : x ∈ A) (h : ∀ f, DifferentialOn A f → Kills L f → f x = 0) : x ∈ L := by
  by_contra hx
  obtain ⟨f,hf,h₁,h₂⟩ := detect_differential hl hp ha hx
  exact one_ne_zero (h₂.symm.trans (h f hf h₁))

end Pythagorean.Faces

