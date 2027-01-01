import Pythagorean.FHFixed
import Pythagorean.FHSupremum

/-!
# The averaged error can be bounded after taking the supremum over lengths
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open MeasureTheory

universe u

/-- The same integrable majorant works for every length, pointwise on Ω.
The order of quantifiers permits choosing the length separately at each ω. -/
theorem maximal_plans {d : ℕ} (ho : AtOrder d) {ε : ℝ} (he : 0 < ε)
    {δ : ℕ → ℕ → ℝ} (hδ : ∀ Q R, 0 < Q → 0 < R → 0 < δ Q R) :
    ∃ B : ℕ, 0 < B ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (F : Ensemble Ω),
        ∃ P T : Plan, P.R ≤ B ∧ T.R ≤ B ∧ P.Refines T ∧
          ∃ e : Ω → ℝ, Integrable e μ ∧ (∫ ω, e ω ∂μ) ≤ ε ∧
          ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ N → N ≤ M →
            PositiveKernel (P.K M) ∧ PositiveKernel (T.K M) ∧
            (∀ f, Multiplicative f → Three d P.Q P.R N δ (P.K M) (T.K M) f) ∧
            ∀ ω, avg (fun x => ‖Error N (P.K M) (T.K M) (F.value ω) x‖) ≤ e ω := by
  obtain ⟨I,hi,hs,B,hb,hb',hc⟩ := Fixed.test_list ho hδ he
  refine ⟨B,hb,?_⟩
  intro Ω _ μ _ F
  obtain ⟨s,hm,ha⟩ := Fixed.Cheap.maximal μ F hc hi hb'
  have ht := hb' s hm
  refine ⟨s.P,s.T,s.left_le.trans ht,s.right_le.trans ht,s.refines,
    fun ω => Fixed.maximal s (2*B) (F.value ω),Fixed.maximal_integrable μ F ht,ha,?_⟩
  intro M N hM hn hl
  obtain ⟨hp,hk,hh⟩ := Fixed.Stage.output (hs s hm)
    ((Nat.mul_le_mul_left 2 ht).trans (hn.trans hl)) hl
  exact ⟨hp,hk,hh,fun ω => Fixed.majorizes ht (F.law ω) ⟨M,N,hM.out,hl⟩ hn⟩

/-- In the setting of Theorem 2.1 the error bound is integrable and independent
of both the prefix length and the prime cycle length. It can depend on f. -/
theorem maximal_law (hi : Scale.Inverse) {s : ℕ} (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε)
    (G : ℕ → ℕ → ℝ → ℝ) (hg : ∀ Q R, 0 < Q → 0 < R → 0 < G Q R ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ (ν : Measure functions) [IsProbabilityMeasure ν],
      ∃ P T : Plan, P.R ≤ B ∧ T.R ≤ B ∧ P.Refines T ∧
        ∃ e : functions → ℝ, Integrable e ν ∧ (∫ f, e f ∂ν) ≤ ε ∧
        ∀ M N : ℕ, ∀ [Fact M.Prime], 2*B ≤ N → N ≤ M →
          PositiveKernel (P.K M) ∧ PositiveKernel (T.K M) ∧
          (∀ f, Multiplicative f →
            cut N M f = smooth N (P.K M) f + Noise N (T.K M) f +
              Error N (P.K M) (T.K M) f ∧
            Plan.Structured P.Q P.R (smooth N (P.K M) f) ∧
            gowers s (Noise N (T.K M) f) ≤ 1/G P.Q P.R ε) ∧
          ∀ f : functions, avg (fun x => ‖Error N (P.K M) (T.K M) f.val x‖) ≤ e f := by
  obtain ⟨B,hb,h⟩ := maximal_plans.{0} (of_inverse hi (s-1)) he
    (δ := fun q r => 1/G q r ε) (fun q r hq hr => one_div_pos.mpr (hg q r hq hr))
  refine ⟨B,hb,?_⟩
  intro ν hν
  obtain ⟨P,T,hp,ht,hr,e,h₁,h₂,ha⟩ := h ν canonical
  refine ⟨P,T,hp,ht,hr,e,h₁,h₂,?_⟩
  intro M N hM hn hl
  obtain ⟨hk,hk',hv,hw⟩ := ha M N hn hl
  refine ⟨hk,hk',?_,hw⟩
  intro f hf
  obtain ⟨⟨hd,_⟩,hst,_,_,_,hu⟩ := hv f hf
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hu
  exact ⟨hd,hst,(gowers_le_iff _ _ (one_div_pos.mpr (hg _ _ P.period P.R_pos)).le).mpr hu⟩

end Pythagorean.Cube.FH
