import Pythagorean.JointStrong
import Pythagorean.FixedSpace

/-!
# The first and relative ratios project onto the invariant vectors

The hypothesis on the scalar multiplier is stated for an arbitrary
ratio, so the same projection argument works for both ratios.
-/

noncomputable section

namespace Pythagorean.Joint

open Filter Successive Sieve Spectrum Spectrum.Polynomial
open scoped Topology InnerProductSpace

instance five_neBot : five.NeBot := by
  constructor
  intro he
  have ht : ∀ᶠ _ in five, False := by rw [he]; simp
  obtain ⟨_,h₁⟩ := (eventually_curry_iff.mp ht).exists
  obtain ⟨_,h₂⟩ := (eventually_curry_iff.mp h₁).exists
  obtain ⟨_,h₃⟩ := (eventually_curry_iff.mp h₂).exists
  obtain ⟨_,h₄⟩ := (eventually_curry_iff.mp h₃).exists
  exact h₄.exists.choose_spec

def HaarLimit (r : Param → D) : Prop :=
  ∀ ⦃χ : D →* Circle⦄, χ ≠ 1 →
    Tendsto (fun i => (weights i).complex fun p => (χ (r p):ℂ)) five (𝓝 0)

variable {r : Param → D} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Spectrum.Unitary V} {v g : V}

theorem haar_scalar (h : HaarLimit r) : ScalarLimit weights five r := by
  classical
  let b := fun ω => if phase ω = 1 then (1:ℂ) else 0
  have hb (ω) : b ω = 0 ∨ b ω = 1 := by unfold b; split <;> simp
  refine scalar_mean_square fatou_five hb (fun ω => ?_)
  by_cases hc : phase ω = 1
  · simp only [b,if_pos hc,Weights.symbol_eq,value,hc,MonoidHom.one_apply,Circle.coe_one,
      Weights.complex,← Finset.sum_smul,Weights.sum_toReal,one_smul]
    exact tendsto_const_nhds
  rw [show b ω = 0 from if_neg hc]
  exact h hc

theorem second_scalar (h : Cancellation) : ScalarLimit weights five legTwo := by
  obtain ⟨b,hb,ht,_⟩ := dichotomy_of_cancellation h
  exact scalar_mean_square fatou_five hb ht

theorem haar_invariant (h : HaarLimit r)
    (hg : Tendsto (fun i => S.avg (weights i) r v) five (𝓝 g)) (q : D) :
    S.T q g = g := by
  have ht : Tendsto (fun i => S.avg (weights i) r v -
      S.avg (weights i) (fun p => q * r p) v) five (𝓝 0) := by
    apply S.avg_sub_avg
    intro ω
    simp only [translate_symbol]
    by_cases hc : phase ω = 1
    · have e : value q ω = 1 := by rw [value,hc,MonoidHom.one_apply,Circle.coe_one]
      simp only [e,one_mul,sub_self]
      exact tendsto_const_nhds
    have hl : Tendsto (fun i => (average (weights i) r).symbol ω) five (𝓝 0) := h hc
    simpa only [mul_zero,sub_zero] using hl.sub (hl.const_mul (value q ω))
  have hh : Tendsto (fun i => S.avg (weights i) (fun p => q * r p) v)
      five (𝓝 (S.T q g)) := by
    refine (((S.T q).continuous.tendsto _).comp hg).congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply,Unitary.avg,Polynomial.average,Polynomial.apply,map_sum,map_smul,S.mul]
  exact (sub_eq_zero.mp (tendsto_nhds_unique (hg.sub hh) ht)).symm

theorem haar_orthogonal [CompleteSpace V] (h : HaarLimit r)
    (hv : ∀ g, (∀ q, S.T q g = g) → ⟪v,g⟫_ℝ = 0) :
    Tendsto (fun i => S.avg (weights i) r v) five (𝓝 0) := by
  obtain ⟨w,hw⟩ := S.strong_limit (haar_scalar h) v
  have ha := haar_invariant h hw
  have he := (Unitary.fixed_of_invariant ha).inner hw
  rw [real_inner_self_eq_norm_sq,hv w ha] at he
  have hz : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  exact hz ▸ hw

theorem first_haar (hs : Cube.Structure) : HaarLimit legOne := fun _ h => hs.first_zero h

theorem ratio_haar (hs : Cube.Structure) : HaarLimit legRatio := fun _ h => hs.ratio_zero h

end Pythagorean.Joint

