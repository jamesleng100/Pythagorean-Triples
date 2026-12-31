import Pythagorean.PowerDerivative

/-!
# Finitely many exceptional slopes on a compact part of the parameter interval
-/

noncomputable section

namespace Pythagorean.Local

open Filter Set Complex
open scoped Topology

variable {a b c t x : ℂ} {K : Set ℂ}

theorem analytic_test (a b c t : ℂ) (hx : x ∈ domain) :
    AnalyticAt ℂ (powerTest a b c t) x := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [domain_open.mem_nhds hx] with z hz
  exact (test_derivative a b c t hz).differentiableAt

def exceptionalZeros (K : Set ℂ) (a b c t : ℂ) :=
  {z | z ∈ K ∧ powerTest a b c t z = 0 ∧ ¬(t = 0 ∨ (t = 1 ∧ a = -c))}

theorem finite_zeros (hK : IsCompact K) (hs : K ⊆ domain) (a b t : ℂ) (hc : c ≠ 0) :
    (exceptionalZeros K a b c t).Finite := by
  by_contra hi
  obtain ⟨x,hx,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hK (fun _ h => h.1)
  have hd := hs hx
  have hh := accPt_iff_frequently_nhdsNE.mp ha
  have he := (analytic_test a b c t hd).frequently_zero_iff_eventually_zero.mp
    (hh.mono fun _ h => h.2.1)
  obtain ⟨_,_,_,hn⟩ := hh.exists
  apply hn
  by_cases ht : t = 0
  · exact Or.inl ht
  have h₁ := identify_exponent hd ht hc he
  have h₂ := identify_term hd ht he
  rw [h₁,term,one_mul,exp_log (slitPlane_ne_zero hd.1)] at h₂
  exact Or.inr ⟨h₁,mul_right_cancel₀ (slitPlane_ne_zero hd.1) h₂⟩

def interval (r : ℝ) : Set ℂ := Complex.ofReal '' Icc r (3/4)

theorem first_compact {r : ℝ} (h : 0 < r) :
    IsCompact (interval r) ∧ interval r ⊆ domain := by
  refine ⟨isCompact_Icc.image continuous_ofReal,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨Or.inl ?_,Or.inl ?_⟩
  · rw [ofReal_re]; exact h.trans_le hx.1
  rw [sub_re,one_re,ofReal_re]
  linarith [hx.2]

end Pythagorean.Local

