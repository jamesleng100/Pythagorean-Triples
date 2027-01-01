import Pythagorean.CodeBase
import Pythagorean.CountingMap
import Pythagorean.CountingSigma

/-!
# Counting labels on the base of the extension

The same set of points is used with two different sigma algebras.
The forgetful map onto the smaller sigma algebra preserves the
counting measure, which will give separability for the smaller space.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

structure Ground (A : System) where
  point : A.X

namespace Ground

instance (A : System) : MeasurableSpace (Ground A) := A.U.comap point

theorem base_meas : Measurable[inferInstance,A.U] (point (A := A)) :=
  Measurable.of_comap_le le_rfl

theorem wrap_base : Measurable[A.U,inferInstance] (mk (A := A)) := by
  rintro _ ⟨S,hS,rfl⟩
  exact hS

theorem wrap_meas : Measurable (mk (A := A)) := wrap_base.mono A.closed.1 le_rfl

def law (A : System) := A.μ.map (mk (A := A))

instance (A : System) : IsProbabilityMeasure (law A) :=
  Measure.isProbabilityMeasure_map wrap_meas.aemeasurable

theorem wrap : MeasurePreserving mk A.μ (law A) := ⟨wrap_meas,rfl⟩

end Ground

open Catalogue

variable [Nonempty A.X]

structure Kind (A : System) [Nonempty A.X] (P : Ultrafilter Five) where
  F : Catalogue A P
  L : ℕ → A.X → Name
  lists : F.Lists L
  τ : Tag A P
  realized : τ ∈ F.types L

namespace Kind

variable (k : Kind A P)

abbrev Space (A : System) := Ground A × Name

abbrev present (x : A.X) (c : Name) : Prop := k.F.layer k.τ x c

def ground : Enumeration (Ground A) Name where
  read n x := k.L n x.point
  keep x c := k.present x.point c ∧ ∃ n, k.L n x.point = c
  meas n := (k.lists.1 n).comp Ground.base_meas
  check n := by
    have hm (m) : Measurable (fun x : Ground A => k.L m x.point) :=
      (k.lists.1 m).comp Ground.base_meas
    exact (k.F.layer_base k.τ Ground.base_meas (hm n)).inter
      (some_meas (p := fun (x : Ground A) m => k.L m x.point = k.L n x.point)
        (fun m => measurableSet_eq_fun (hm m) (hm n)))

theorem ground_full (x : Ground A) : k.ground.Full x :=
  fun _ h => h.2

abbrev ζ := k.ground.lift (Ground.law A)

def lines : Enumeration A.X Name where
  read := k.L
  keep := k.present
  meas n := (k.lists.1 n).mono A.closed.1 le_rfl
  check n := k.F.layer_meas k.τ measurable_id ((k.lists.1 n).mono A.closed.1 le_rfl)

theorem line_cover : ∀ᵐ x ∂A.μ, k.lines.Full x :=
  k.lists.2.mono fun _ hx c hc => hx c hc.1

theorem ground_preserving :
    MeasurePreserving (Prod.map Ground.mk id) (k.lines.lift A.μ) k.ζ := by
  refine Enumeration.lift_preserving Ground.wrap measurable_id k.line_cover
    (Eventually.of_forall k.ground_full) ?_
  filter_upwards [k.line_cover] with x hx
  exact ⟨fun i hi => ⟨hi,hx i hi⟩,fun _ _ _ _ h => h,fun j hj => ⟨j,hj.1,rfl⟩⟩

theorem lift_supported : ∀ᵐ y ∂k.ζ, k.present y.1.point y.2 :=
  k.ground.ae_lift (k.F.layer_base k.τ (Ground.base_meas.comp measurable_fst) measurable_snd)
    (Eventually.of_forall fun _ _ hc => hc.1)

end Kind
end Pythagorean.Codes

