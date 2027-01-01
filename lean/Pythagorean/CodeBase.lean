import Pythagorean.CodePartition

/-!
# Which sigma algebras see the label data

Membership in a type is visible in the original base and the name.
The tuple test uses the enlarged base. All maps in the test can
vary over an arbitrary parameter space.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable {Y Z : Type} [n : MeasurableSpace Y] [MeasurableSpace Z]

theorem probability_meas {κ : Y → Measure Z} [∀ y, IsProbabilityMeasure (κ y)]
    (h : ∀ S, MeasurableSet S → Measurable (fun y => (κ y).real S)) : Measurable κ := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have he (y : Y) : ENNReal.ofReal ((κ y).real S) = κ y S :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  simpa only [he] using (h S hS).ennreal_ofReal

theorem state_base (A : System) : Measurable[A.U,inferInstance] (fun x => state A x) :=
  probability_meas (n := A.U) (κ := state A) (fun _ h => mass_meas A.closed.1 h)

theorem draw_base (A : System) (P : Ultrafilter Five) (i : Position) :
    Measurable[A.U,inferInstance] (fun x => drawLaw A P i x) :=
  probability_meas (n := A.U) (κ := drawLaw A P i) (fun _ h => slot_mass A.closed.1 (A.triple P).law i h)

theorem fibre_base (A : System) (P : Ultrafilter Five) :
    Measurable[A.Q P,inferInstance] (fun y => fibre A P y) :=
  probability_meas (n := A.Q P) (κ := fibre A P) (fun _ h => mass_meas (A.Q_le P) h)

namespace Catalogue
variable (F : Catalogue A P)
variable {u : Y → A.X} {c : Y → Name} {d : Y → Three A.X}

theorem common_base (hu : Measurable[n,A.U] u) (hc : Measurable c) :
    MeasurableSet {y | F.common (u y) (c y)} := by
  unfold common
  refine some_meas fun a => ?_
  exact (ae_meas (ν := fun y => drawLaw A P a.i (u y)) ((draw_base A P a.i).comp hu)
    (p := fun y z => ¬ F.available a z (c y))
    (F.available_meas a measurable_snd (hc.comp measurable_fst)).compl).compl

theorem entry_base (a : Components.Order) {t : Y → Tuple} (hd : Measurable[n,A.Q P] d)
    (ht : Measurable t) : MeasurableSet {y | Legal (fibre A P (d y)) (states A (d y)) a (t y)} :=
  match_meas (ν := fun y => fibre A P (d y)) (b := fun y => states A (d y))
    ((fibre_base A P).comp hd) (fun i => (state_base A).comp ((slot_meas A P i).comp hd)) a ht

variable [Nonempty A.X]

theorem given_base (i : Position) (hu : Measurable[n,A.U] u) (hd : Measurable d) :
    Measurable (fun y => given A P i (d y,u y)) := by
  apply probability_meas
  intro R hr
  have he (y : Y) : (given A P i (d y,u y)).real R =
      ∫ v, (sliceLaw (column A P) i (d y,v)).real R ∂state A (u y) :=
    posterior_value (column A P) A.μ A.closed.1 i _ _ hr
  simp only [he]
  exact expectation (ν := fun y => state A (u y)) ((state_base A).comp hu)
    (f := fun y v => (sliceLaw (column A P) i (d y,v)).real R)
    (((sliceLaw (column A P) i).measurable_coe hr).ennreal_toReal.comp
      ((hd.comp measurable_fst).prodMk measurable_snd))

theorem belongs_base (a : Components.Order) (hu : Measurable[n,A.U] u) (hc : Measurable c)
    (hd : Measurable d) : MeasurableSet {y | F.belongs a (u y) (c y) (d y)} :=
  ae_meas (ν := fun y => given A P a.i (d y,u y)) (given_base a.i hu hd)
    (p := fun y z => F.available a z (c y)) (F.available_meas a measurable_snd (hc.comp measurable_fst))

theorem tag_base (τ : Tag A P) (hu : Measurable[n,A.U] u) (hc : Measurable c) :
    MeasurableSet {y | F.tag (u y) (c y) = τ} := by
  by_cases h : ∃ v e, F.tag v e = τ
  · obtain ⟨v,e,rfl⟩ := h
    simp only [F.tag_eq_iff]
    refine all_meas fun a => ae_meas (ν := fun _ => (A.triple P).law) measurable_const
      (p := fun y d => F.belongs a (u y) (c y) d ↔ F.belongs a v e d) ?_
    have h₁ := F.belongs_base a (d := @Prod.snd Y (Three A.X))
      (hu.comp measurable_fst) (hc.comp measurable_fst) measurable_snd
    have h₂ : MeasurableSet {p : Y × Three A.X | F.belongs a v e p.2} :=
      F.belongs_meas a measurable_const measurable_const measurable_snd
    simp only [iff_iff_implies_and_implies]
    exact (imp_meas h₁ h₂).inter (imp_meas h₂ h₁)
  have he : {y | F.tag (u y) (c y) = τ} = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy => h ⟨u y,c y,hy⟩
  rw [he]
  exact MeasurableSet.empty

theorem layer_base (τ : Tag A P) (hu : Measurable[n,A.U] u) (hc : Measurable c) :
    MeasurableSet {y | F.layer τ (u y) (c y)} :=
  (F.common_base hu hc).inter (F.tag_base τ hu hc)

end Catalogue
end Pythagorean.Codes

