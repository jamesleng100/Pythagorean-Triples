import Pythagorean.ExtractForm
import Pythagorean.LineGraphs

/-!
# A surviving real test gives a nonzero complex integral on the limiting joining
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

variable {J : Joining μ} {f : X → ℝ} {B C : Set X}

def flag (B : Set X) := B.indicator (fun _ => (1:ℂ))

theorem flag_disk (hB : MeasurableSet[U] B) : Disk U (flag B) := by
  letI : MeasurableSpace X := U
  exact (show Disk U (fun _ : X => (1:ℂ)) from
    ⟨measurable_const,fun _ => (norm_one (α := ℂ)).le⟩).cut hB

theorem rectangle (J : Joining μ) (hB : MeasurableSet B) (C : Set X) (f : X → ℝ) :
    form J.law C (flag B) (fun x => (f x:ℂ)) =
      ((∫ y in B ×ˢ (univ ×ˢ C), f (mid y) ∂J.law : ℝ):ℂ) := by
  have he : (fun y : Three X => flag B (left y) * (f (mid y):ℂ)) =
      (left ⁻¹' B).indicator (fun y => (f (mid y):ℂ)) := by
    funext y
    by_cases h : left y ∈ B <;> simp [flag,h]
  have hh : (left ⁻¹' B : Set (Three X)) ∩ (right ⁻¹' C) = B ×ˢ (univ ×ˢ C) := by
    ext x
    simp [left,right]
  rw [form,he,integral_indicator (J.fst.measurable hB),
    Measure.restrict_restrict (J.fst.measurable hB),hh,integral_complex_ofReal]

variable {ι : Type} {P : Ultrafilter ι} {u : ι → Weights} {T : Action μ}

theorem survival (h : WeightedLimit T u P J) (hf : Integrable f μ)
    (hb : ∀ᵐ y ∂μ, |f y| ≤ 1) (hs : Survives T u P f) :
    ∃ (B C : Set X) (w : Space μ), MeasurableSet B ∧ MeasurableSet C ∧
      (⇑w =ᵐ[μ] fun x => (f x:ℂ)) ∧ form J.law C (flag B) w ≠ 0 := by
  obtain ⟨B,C,hB,hC,ht⟩ := hs
  have hw : MemLp (fun x => (f x:ℂ)) 2 μ :=
    MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.1) 1
      (hb.mono fun x hx => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx)
  refine ⟨B,C,hw.toLp _,hB,hC,hw.coeFn_toLp,?_⟩
  rw [form_congr J C (EventuallyEq.rfl) hw.coeFn_toLp,rectangle J hB,Ne,Complex.ofReal_eq_zero]
  intro he
  apply ht
  have hh := h.mid hB MeasurableSet.univ hC hf
  rwa [he] at hh

end Pythagorean.Extraction

