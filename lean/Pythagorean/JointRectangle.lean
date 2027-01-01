import Pythagorean.JointIndicator
import Pythagorean.JointPullback
import Pythagorean.TwistedProjection
import Pythagorean.JoiningAction
import Pythagorean.RectangleTest

/-!
# Rectangles in the opposite pair of a weighted joining

The joining need only be a limit along a refinement of the five
successive limits. The spectral estimates precede this refinement.
-/

noncomputable section

namespace Pythagorean

open Filter MeasureTheory Set Sieve Successive Spectrum Joint
open scoped Topology InnerProductSpace

variable {X : Type} [m : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {S : Action μ} {J : Joining μ} {F : Filter Five} {B C : Set X}

abbrev Joining.pairSpace (_J : Joining μ) : MeasurableSpace (Three X) :=
  (inferInstance : MeasurableSpace (X × X)).comap Prod.snd

theorem Joining.pairSpace_le (L : Joining μ) :
    L.pairSpace ≤ (inferInstance : MeasurableSpace (Three X)) :=
  measurable_snd.comap_le

namespace WeightedLimit

theorem left_pairing (h : WeightedLimit S weights F J) (f : Lp ℝ 2 μ)
    (hb : MeasurableSet B) (hc : MeasurableSet C) :
    Tendsto (fun i => (weights i).mean fun p =>
      ⟪S.koopman.T (legOne p) f,(cut μ hc).op (S.koopman.T (legTwo p) (event μ hb))⟫_ℝ)
      F (𝓝 (∫ t in Prod.snd ⁻¹' (B ×ˢ C), f (left t) ∂J.law)) := by
  have hf : Integrable (⇑f) μ := (Lp.memLp f).integrable fact_one_le_two_ennreal.elim
  have hf' (p) : Integrable (fun t => f (left t)) (μ.map (S.sample p)) :=
    (S.sample_marginal p (a := left) measurable_fst
      (S.preserves (posNat p.first))).integrable_comp_of_integrable hf
  have ht := Joining.test_slot (J := J) (F := F) (u := fun i => (weights i).joining S)
    (E := Prod.snd ⁻¹' (B ×ˢ C)) (π := left) (fun L => L.fst)
    (fun A ha => h A B C ha hb hc) hf
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  exact ((weights i).setIntegral S (measurable_snd (hb.prod hc)) hf').trans
    ((weights i).mean_congr fun p _ => sample_pairing S p f hb hc)

variable [F.NeBot] {γ : D →* Circle} {u : Double (Lp ℝ 2 μ)}

theorem left_rectangles (h : WeightedLimit S weights F J)
    (hp : F ≤ five) (hs : Cube.Structure) (hu : (S.koopman.twist γ).Fixed weights five legTwo u)
    (hz : Tendsto (fun i => S.koopman.avg (weights i) legOne u.fst) five (𝓝 0))
    (hb : MeasurableSet B) (hc : MeasurableSet C) :
    (∫ t in Prod.snd ⁻¹' (B ×ˢ C), u.fst (left t) ∂J.law) = 0 :=
  tendsto_nhds_unique (h.left_pairing _ hb hc)
    (((cut μ hc).mixed S.koopman γ u (event μ hb) hs hu hz).mono_left hp)

theorem left_centred (h : WeightedLimit S weights F J)
    (hp : F ≤ five) (hs : Cube.Structure) {v : Lp ℝ 2 μ}
    (hv : Tendsto (fun i => S.koopman.avg (weights i) legOne v) five (𝓝 0))
    (hu : Tendsto (fun i => (S.koopman.twist γ).avg (weights i) legTwo
      (Twisted.embed v)) five (𝓝 u)) :
    Centered J.law J.pairSpace (⇑(pull J.fst u.fst)) := by
  have ht := (S.koopman.twist γ).fixed_limit (second_scalar hs.scalar_cancellation) hu
  have hz := twisted_orthogonal hs hv hu
  have hi := J.fst.integrable_comp_of_integrable
    ((Lp.memLp u.fst).integrable fact_one_le_two_ennreal.elim)
  rintro _ ⟨E,he,rfl⟩
  refine (integral_congr_ae (ae_restrict_of_ae (pull_apply J.fst u.fst))).trans ?_
  exact zero_on_prod measurable_snd hi (fun _ _ hb hc => h.left_rectangles hp hs ht hz hb hc) he

end WeightedLimit

end Pythagorean

