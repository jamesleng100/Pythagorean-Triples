import Pythagorean.ComponentLaw
import Pythagorean.SatingEnergy

/-!
# Conditional laws from sating

Projection identities in L² give simultaneous equalities of kernels.
This allows restriction to any intervening field carrying the old data.
-/

noncomputable section

namespace Pythagorean

open Filter MeasureTheory ProbabilityTheory Joint Successive Relative Spectrum
open scoped ProbabilityTheory

namespace Components

variable {X Y : Type} {U : MeasurableSpace X} {V : MeasurableSpace Y}
  [m : MeasurableSpace X] [n : MeasurableSpace Y] [StandardBorelSpace X]
  [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} [IsProbabilityMeasure ν] {π : Y → X}

theorem mass_project (hu : U ≤ m) {A : Set X} (ha : MeasurableSet A) :
    ⇑(project hu (event μ ha)) =ᵐ[μ] fun x => (conditional μ hu x).real A :=
  (project_apply hu _).trans ((condExp_congr_ae (event_apply ha)).trans (local_mass hu ha).symm)

theorem law_of_project (hu : U ≤ m) (hv : V ≤ n) (hp : MeasurePreserving π ν μ)
    (h : ∀ v : Lp ℝ 2 μ, project hv (pull hp v) = pull hp (project hu v)) :
    ∀ᵐ y ∂ν, MeasurePreserving π (conditional ν hv y) (conditional μ hu (π y)) := by
  have he : ∀ᵐ y ∂ν, (conditional ν hv y).map π = conditional μ hu (π y) := by
    apply ae_ext
    intro A ha
    have hm := sample_meas ha
    have hl := mass_project (μ := ν) hv (hp.measurable hm)
    rw [← pull_event hp hm,h] at hl
    filter_upwards [hl,pull_apply hp (project hu (event μ hm)),
      hp.quasiMeasurePreserving.ae (mass_project hu hm)] with y h₁ h₂ h₃
    rw [Measure.real,Measure.map_apply hp.measurable hm]
    exact h₁.symm.trans (h₂.trans h₃)
  exact he.mono fun _ hh => ⟨hp.measurable,hh⟩

theorem le_fixed (μ : Measure X) [IsProbabilityMeasure μ] (hu : U ≤ m) :
    U ≤ fixed μ (conditional μ hu) := by
  intro A ha
  refine ⟨hu _ ha,?_⟩
  filter_upwards [constant (μ := μ) hu (ind_meas (m := U) ha)] with x hx
  filter_upwards [hx] with y hy
  by_cases h₁ : y ∈ A <;> by_cases h₂ : x ∈ A <;> simp [ind,h₁,h₂] at hy ⊢

end Components

namespace Sating

open Components

variable {A B : System} {P : Ultrafilter Five}

theorem System.Sated.kernel (h : A.Sated P) (f : Factor A B) (d : FieldIndex) :
    ∀ᵐ x ∂(B.triple P).law, MeasurePreserving (tripleMap f.π)
      (conditional (B.triple P).law (B.info_le P d) x)
      (conditional (A.triple P).law (A.info_le P d) (tripleMap f.π x)) :=
  law_of_project (A.info_le P d) (B.info_le P d) (f.joining P) (h B f d)

theorem System.Sated.law (h : A.Sated P) (f : Factor A B) (d : FieldIndex) :
    PreservesLaw (B.triple P).law (A.triple P).law (tripleMap f.π) (B.info P d) (A.info P d) :=
  (preserves_fixed (A.info_le P d) (stationary (B.info_le P d)) (f.joining P)
    (h.kernel f d)).restrict_base (le_fixed _ (B.info_le P d))

end Sating

end Pythagorean

