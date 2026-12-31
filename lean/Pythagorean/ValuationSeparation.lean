import Mathlib

/-!
# A valuation separating an infinite-order element in positive characteristic

The intersection of the valuation rings containing the finite prime
ring is its integral closure. Every nonzero element there has finite
multiplicative order.
-/

noncomputable section

namespace Pythagorean.Local

open Set

variable {K : Type} [Field K] {x : Kˣ}

theorem integral_torsion (R : Subring K) [Finite R] (h : IsIntegral R (x:K)) :
    IsOfFinOrder x := by
  let A := Algebra.adjoin R {(x:K)}
  have : Module.Finite R A := Algebra.finite_adjoin_simple_of_isIntegral h
  have : Finite A := Module.finite_of_finite R
  let y : A := ⟨(x:K),Algebra.subset_adjoin rfl⟩
  by_contra hn
  have hi : Function.Injective (fun n : ℕ => y^n) := by
    intro m n he
    apply (injective_pow_iff_not_isOfFinOrder.mpr hn)
    apply Units.ext
    rw [Units.val_pow,Units.val_pow]
    have hh := congrArg A.val he
    rw [map_pow,map_pow] at hh
    exact hh
  exact Set.infinite_range_of_injective hi (Set.toFinite _)

theorem nontrivial_value (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (h : ¬ IsOfFinOrder x) :
    ∃ V : ValuationSubring K, 1 < V.valuation (x:K) := by
  let φ := algebraMap (ZMod p) K
  let R := φ.range
  have : Finite R := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  by_contra! hn
  have hh : (x:K) ∈ (integralClosure (Subring.closure (R : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset]
    exact Subring.mem_iInf.mpr fun V => V.val.mem_of_valuation_le_one _ (hn V.val)
  rw [Subring.closure_eq] at hh
  exact h (integral_torsion R hh)

end Pythagorean.Local

