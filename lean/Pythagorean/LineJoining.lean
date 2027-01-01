import Pythagorean.LineApproximation
import Pythagorean.LawPosition

/-!
# Convergence of complex trilinear correlations on a joining
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {X ι : Type} [m : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {u : ι → Joining μ} {P : Filter ι} {J : Joining μ}

def ConvergesOnBoxes (u : ι → Joining μ) (P : Filter ι) (J : Joining μ)
    (c : Three X → ℂ) : Prop :=
  ∀ A B C : Set X, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    Tendsto (fun i => ∫ t in A ×ˢ (B ×ˢ C), c t ∂(u i).law)
      P (𝓝 (∫ t in A ×ˢ (B ×ˢ C), c t ∂J.law))

theorem initial (h : Joining.Boxes u P J) :
    ConvergesOnBoxes u P J (fun _ => 1) := by
  intro A B C ha hb hc
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top J.law (A ×ˢ (B ×ˢ C)))).tendsto.comp
    (h _ _ _ ha hb hc)
  simp only [setIntegral_const,Measure.real]
  exact ht.smul tendsto_const_nhds

theorem ConvergesOnBoxes.slot {c : Three X → ℂ} (ht : ConvergesOnBoxes u P J c)
    (hc : Disk inferInstance c) (j : Position) {f : X → ℂ} (hf : Disk m f) :
    ConvergesOnBoxes u P J (fun t => f (j.view t) * c t) := by
  intro A B C ha hb hd
  let E := A ×ˢ (B ×ˢ C)
  have hE : MeasurableSet E := ha.prod (hb.prod hd)
  have he (L : Joining μ) : (∫ t in A ×ˢ (B ×ˢ C), f (j.view t) * c t ∂L.law) =
      ∫ t, f (j.view t) * E.indicator c t ∂L.law := by
    change (∫ t in E, f (j.view t) * c t ∂L.law) = _
    rw [← integral_indicator hE]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      by_cases h : t ∈ E <;> simp [h])
  simp only [he]
  refine slot_tendsto (j.marginal J) (fun i => j.marginal (u i))
    (hc.cut hE) hf.integrable ?_
  intro D hD
  obtain ⟨L,M,N,hl,hm,hn,hcut⟩ := j.cut ha hb hd hD
  have hh (K : Joining μ) : (∫ t in j.view ⁻¹' D, E.indicator c t ∂K.law) =
      ∫ t in L ×ˢ (M ×ˢ N), c t ∂K.law := by
    rw [setIntegral_indicator hE,hcut]
  simp only [hh]
  exact ht _ _ _ hl hm hn

theorem trilinear_limit (h : Joining.Boxes u P J) {f g k : X → ℂ}
    (hf : Disk m f) (hg : Disk m g) (hk : Disk m k) :
    Tendsto (fun i => ∫ t, f (left t) * (g (mid t) * k (right t)) ∂(u i).law)
      P (𝓝 (∫ t, f (left t) * (g (mid t) * k (right t)) ∂J.law)) := by
  have ho : Disk (inferInstance : MeasurableSpace (Three X)) (fun _ => (1:ℂ)) :=
    ⟨measurable_const,fun _ => by simp⟩
  have ht := (initial h).slot ho .third hk
  have hu := ht.slot ((hk.comp J.thd.measurable).mul ho) .second hg
  have hv := hu.slot ((hg.comp J.snd.measurable).mul ((hk.comp J.thd.measurable).mul ho)) .first hf
  simpa [Position.view] using
    hv univ univ univ .univ .univ .univ

end Pythagorean.Lines

