import Pythagorean.Rotation

/-!
# The translation test at each of the ratios involving the first coordinate
-/

noncomputable section

namespace Pythagorean

open Filter TopologicalSpace
open scoped Topology

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

def CompactTest (u : ι → Weights) (P : Ultrafilter ι) (r : Param → D) : Prop :=
  ∀ {G : Type} [CommGroup G] [TopologicalSpace G] [MetrizableSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (η : D →* G) (f : G → ℝ), Continuous f → ∀ q : D,
    Tendsto (fun i => (u i).mean fun p =>
      f (η (r p)) - f (η q * η (r p))) P (𝓝 0)

theorem RotationTest.first (h : RotationTest u P) : CompactTest u P legOne := by
  intro G _ _ _ _ _ η f hf q
  exact h η (f ∘ Prod.fst) (hf.comp continuous_fst) q

theorem RotationTest.ratio (h : RotationTest u P) : CompactTest u P legRatio := by
  intro G _ _ _ _ _ η f hf q
  have ht := h η (fun p => f (p.1 / p.2)) (hf.comp (show Continuous (fun p : G × G => p.1 / p.2) by fun_prop)) q
  have he (p) : η (legOne p) / η (legTwo p) = η (legRatio p) := by
    rw [← map_div,legOne_div_legTwo]; rfl
  simpa only [mul_div_assoc,he] using ht

end Pythagorean
