import Pythagorean.JointDiffuse
import Pythagorean.LawProjection

/-!
# Independence of the least factor from the opposite pair

The base is chosen in the original ergodic system. Its pullback works
simultaneously on every extension, for every refining ultrafilter.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter Relative Sieve Successive

variable {X V : Type} {W : MeasurableSpace X} [m : MeasurableSpace X] [MeasurableSpace V]
  {μ : Measure X} {ν : Measure V} [IsProbabilityMeasure ν] {π : V → X}
  {P : Ultrafilter Five}

def Joint.secondFamily : Family Five where
  u := weights
  lim := five
  r := legTwo

abbrev Joint.base (S : Action μ) := Family.least S secondFamily

theorem Joining.first_of_probes (J : Joining ν) (hw : W ≤ m) (hp : Measurable π)
    (hs : Separated J.law (π ∘ left) (Family.probes J.law J.pairSpace) W)
    {A : Set X} (ha : MeasurableSet[W] A) : J.FirstIndependent (π ⁻¹' A) := by
  intro B hb
  let D : Set (Three V) := Prod.snd ⁻¹' (B ×ˢ B)
  let E := (π ∘ left) ⁻¹' A
  have hd : MeasurableSet D := measurable_snd (hb.prod hb)
  have hm : MeasurableSet[J.pairSpace] D := ⟨B ×ˢ B,hb.prod hb,rfl⟩
  let f := D.indicator (fun _ => (1:ℝ))
  have hi : Integrable f J.law := (integrable_const _).indicator hd
  have hf : Relative.center J.law f ∈ Family.probes J.law J.pairSpace := by
    refine ⟨(measurable_const.indicator hm).sub measurable_const,
      hi.sub (integrable_const _),?_⟩
    unfold Relative.center
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  have ht := hs A ha _ hf
  unfold Relative.center f at ht
  rw [integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul,
    setIntegral_indicator hd,integral_indicator hd,setIntegral_const,smul_eq_mul,mul_one,
    setIntegral_const,smul_eq_mul,mul_one] at ht
  have he' : E ∩ D = block (π ⁻¹' A) B := by rfl
  have hd' : D = block univ B := by ext t; simp [D,block,mid,right]
  have hp' : J.law.real E = ν.real (π ⁻¹' A) :=
    congrArg ENNReal.toReal (J.fst.measure_preimage (hp (hw _ ha)).nullMeasurableSet)
  change J.law.real (E ∩ D) - J.law.real E * J.law.real D = 0 at ht
  rw [he',hp',hd'] at ht
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul]
  exact sub_eq_zero.mp ht

theorem Cube.Structure.first_property [IsProbabilityMeasure μ] {S : Action μ}
    (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (he : Invariant.JointlyErgodic S.T μ) :
    FirstProperty S weights P (Joint.base S) := by
  intro V _ _ _ _ _ ν _ T π hm hq A ha
  obtain ⟨J,hJ,_⟩ := exists_weighted_joining T weights P
  have hb := (Family.least_closed S Joint.secondFamily).1
  have ht (q) : ∀ᵐ t ∂J.law, (π ∘ left) (hJ.action.T q t) = S.T q ((π ∘ left) t) :=
    J.fst.quasiMeasurePreserving.ae (hq q)
  apply hJ.firstLimit (hm.measurable (hb A ha))
  apply J.first_of_probes hb hm.measurable _ ha
  apply Family.projection_separation (hm.comp J.fst) ht J.pairSpace_le hJ.inverse_pair
  intro B hB
  exact (hJ.diffuse_base hp hs he hm hq hB).decay fatou_five

end Pythagorean

