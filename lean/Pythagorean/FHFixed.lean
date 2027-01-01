import Pythagorean.FHJointChoice
import Pythagorean.FHGowers

/-!
# Structure theorem II with the same two Fejér plans on every sufficiently long prefix
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open MeasureTheory

universe u

theorem Fixed.Stage.output {d : ℕ} {δ : ℕ → ℕ → ℝ} {s : Fixed.Stage}
    (hg : Fixed.Suitable d δ s) {M N : ℕ} [Fact M.Prime]
    (hm : 2*s.size ≤ M) (hl : N ≤ M) :
    PositiveKernel (s.P.K M) ∧ PositiveKernel (s.T.K M) ∧
      ∀ f, Multiplicative f → Three d s.P.Q s.P.R N δ (s.P.K M) (s.T.K M) f := by
  have ht := s.fits hm
  have hp := s.refines.fits ht
  refine ⟨s.P.prob hp,s.T.prob ht,?_⟩
  intro f hf
  have hu := (s.T.structured ht hl hf).1
  refine ⟨split_three _ _ _ _,s.P.structured hp hl hf,hu,?_,s.gap_bounded ht hl hf,
    hg M ht N hl f hf⟩
  exact fun x => (norm_sub_le _ _).trans
    ((add_le_add (cut_bound hf.disk x) (hu x)).trans_eq (by norm_num))

/-- One pair of smoothing plans works over all sufficiently long prefixes,
on all ambient prime cycles. Their size bound is independent of the law. -/
theorem fixed_plans {d : ℕ} (ho : AtOrder d) {ε : ℝ} (he : 0 < ε)
    {δ : ℕ → ℕ → ℝ} (hδ : ∀ Q R, 0 < Q → 0 < R → 0 < δ Q R) :
    ∃ B : ℕ, 0 < B ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (F : Ensemble Ω),
        ∃ P T : Plan, P.R ≤ B ∧ T.R ≤ B ∧ P.Refines T ∧
          ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ N → N ≤ M →
            PositiveKernel (P.K M) ∧ PositiveKernel (T.K M) ∧
            (∀ f, Multiplicative f → Three d P.Q P.R N δ (P.K M) (T.K M) f) ∧
            avg (fun x => ∫ ω, ‖Error N (P.K M) (T.K M) (F.value ω) x‖ ∂μ) ≤ ε := by
  obtain ⟨B,hb,h⟩ := Fixed.fixed_choice.{u} ho hδ he
  refine ⟨B,hb,?_⟩
  intro Ω _ μ _ F
  obtain ⟨s,hs,hg,ha⟩ := h μ F
  refine ⟨s.P,s.T,s.left_le.trans hs,s.right_le.trans hs,s.refines,?_⟩
  intro M N hM hn hl
  obtain ⟨hp,ht,hh⟩ := Fixed.Stage.output hg ((Nat.mul_le_mul_left 2 hs).trans (hn.trans hl)) hl
  exact ⟨hp,ht,hh,ha M N hn hl⟩

theorem fixed_law {d : ℕ} (ho : AtOrder d) {ε : ℝ} (he : 0 < ε)
    (G : ℕ → ℕ → ℝ → ℝ) (hg : ∀ Q R, 0 < Q → 0 < R → 0 < G Q R ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ (ν : Measure functions) [IsProbabilityMeasure ν],
      ∃ P T : Plan, P.R ≤ B ∧ T.R ≤ B ∧ P.Refines T ∧
        ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ N → N ≤ M →
          PositiveKernel (P.K M) ∧ PositiveKernel (T.K M) ∧
          (∀ f, Multiplicative f →
            Three d P.Q P.R N (fun q r => 1/G q r ε) (P.K M) (T.K M) f) ∧
          avg (fun x => ∫ f : functions, ‖Error N (P.K M) (T.K M) f.val x‖ ∂ν) ≤ ε := by
  obtain ⟨B,hb,h⟩ := fixed_plans.{0} ho he (δ := fun q r => 1/G q r ε)
    (fun q r hq hr => one_div_pos.mpr (hg q r hq hr))
  exact ⟨B,hb,fun ν _ => h ν canonical⟩

theorem fixed_gowers {s : ℕ} (ho : AtOrder (s-1)) (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε)
    (G : ℕ → ℕ → ℝ → ℝ) (hg : ∀ Q R, 0 < Q → 0 < R → 0 < G Q R ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ (ν : Measure functions) [IsProbabilityMeasure ν],
      ∃ Q R : ℕ, 0 < Q ∧ Q ≤ B ∧ 0 < R ∧ R ≤ B ∧
        ∀ M : ℕ, ∀ [Fact M.Prime], 2*B ≤ M →
        ∃ K L : ZMod M → ℂ, PositiveKernel K ∧ PositiveKernel L ∧
          ∀ N : ℕ, 2*B ≤ N → N ≤ M →
          (∀ f, Multiplicative f →
            cut N M f = smooth N K f + Noise N L f + Error N K L f ∧
            smooth N K f + Error N K L f = smooth N L f ∧
            Plan.Structured Q R (smooth N K f) ∧
            gowers s (Noise N L f) ≤ 1/G Q R ε) ∧
          avg (fun x => ∫ f : functions, ‖Error N K L f.val x‖ ∂ν) ≤ ε := by
  obtain ⟨B,hb,h⟩ := fixed_law ho he G hg
  refine ⟨B,hb,?_⟩
  intro ν hν
  obtain ⟨P,T,hp,ht,_,ha⟩ := h ν
  refine ⟨P.Q,P.R,P.period,P.period_le.trans (P.size_le.trans hp),P.R_pos,hp,?_⟩
  intro M hM hm
  refine ⟨P.K M,T.K M,P.prob (Plan.fit_of hp hm),T.prob (Plan.fit_of ht hm),?_⟩
  intro N hn hl
  obtain ⟨_,_,hf,herr⟩ := ha M N hn hl
  refine ⟨?_,herr⟩
  intro f hmul
  obtain ⟨⟨h₁,h₂⟩,hst,_,_,_,hu⟩ := hf f hmul
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hu
  exact ⟨h₁,h₂,hst,(gowers_le_iff _ _ (one_div_pos.mpr (hg _ _ P.period P.R_pos)).le).mpr hu⟩

end Pythagorean.Cube.FH
