import Pythagorean.LabelVectors

/-!
# Matching preserves distances between any two time translates

The conclusion is expressed in the original parameter alone. Thus it
can be integrated over components without choosing measurable versions
of an operator-valued map on the component space.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


variable (ψ : Space A → k.V)

def orbitPoint (i : Position) (q : D) (y : Three A.X) (t : Tuple) :=
  ψ (k.time q (project i (y,t)))

def testMetric (y : Three A.X) (t s : Tuple) (q r : D) : Prop :=
  ‖k.orbitPoint ψ .first q y t‖ = ‖k.orbitPoint ψ .second q y t‖ ∧
    dist (k.orbitPoint ψ .first q y t) (k.orbitPoint ψ .first r y s) =
      dist (k.orbitPoint ψ .second q y t) (k.orbitPoint ψ .second r y s)

def Rigid (y : Three A.X) : Prop :=
  ∀ n m, k.matched y (k.tuples.read n y) → k.matched y (k.tuples.read m y) →
    ∀ q r, k.testMetric ψ y (k.tuples.read n y) (k.tuples.read m y) q r

theorem rigid_meas (hψ : StronglyMeasurable ψ) : MeasurableSet {y | k.Rigid ψ y} := by
  have hm (i : Position) (q : D) (n : ℕ) :
      StronglyMeasurable (fun y => k.orbitPoint ψ i q y (k.tuples.read n y)) :=
    hψ.comp_measurable ((k.time_meas q).comp ((project_meas i).comp (k.tuples.graph_meas n)))
  refine all_meas fun n => all_meas fun m => imp_meas (k.tuples.check n) ?_
  refine imp_meas (k.tuples.check m) (all_meas fun q => all_meas fun r => ?_)
  exact (measurableSet_eq_fun (hm .first q n).norm.measurable (hm .second q n).norm.measurable).inter
    (measurableSet_eq_fun ((hm .first q n).dist (hm .first r m)).measurable
      ((hm .second q n).dist (hm .second r m)).measurable)

theorem rigid_of_motion {y : Three A.X} {F G : k.V →L[ℂ] k.V}
    (hf : ∀ v, ‖F v‖ ≤ ‖v‖) (hg : ∀ v, ‖G v‖ ≤ ‖v‖)
    (he : ∀ q t, k.matched y t →
      F (k.orbitPoint ψ .first q y t) = k.orbitPoint ψ .second q y t ∧
      G (k.orbitPoint ψ .second q y t) = k.orbitPoint ψ .first q y t) : k.Rigid ψ y := by
  intro n m hn hm q r
  obtain ⟨h₁,h₂⟩ := he q _ hn
  obtain ⟨h₃,h₄⟩ := he r _ hm
  refine ⟨?_,Represents.pair_distance hf hg h₁ h₃ h₂ h₄⟩
  simpa only [dist_zero_right] using
    Represents.pair_distance hf hg h₁ (map_zero F) h₂ (map_zero G)

end Kind
end Pythagorean.Codes

