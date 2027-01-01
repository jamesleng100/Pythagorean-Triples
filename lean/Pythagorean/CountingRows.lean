import Pythagorean.CountingFollow

/-!
# Changing the initial row in a labelled square

Counting the matches already removes inactive rows. This lets
us scale the entire matrix law by the reciprocal event mass.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


def rowEntries (i : Position) : Enumeration (Three (Three A.X)) Tuple where
  read n := k.tuples.read n ∘ row i
  keep v t := k.matched (row i v) t
  meas n := (k.tuples.meas n).comp (row_meas i)
  check n := (row_meas i) (k.tuples.check n)

theorem row_corresponds (i j : Position) {v : Three (Three A.X)} (s : k.Square v) :
    Enumeration.Corresponds (k.rowEntries i) (k.rowEntries j) v v (k.follow i j v) where
  into _ ht := s.move ht j
  inj t t' ht ht' he := by
    have hu := congrArg (k.follow j i v) he
    rwa [s.back ht,s.back ht'] at hu
  onto t ht := ⟨_,s.move ht i,s.back ht i⟩

theorem all_matches (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    k.tuples.lift (k.weight⁻¹ • (A.triple P).law) = k.tuples.lift k.weighted := by
  have he : ∀ᵐ y ∂(A.triple P).law, ∀ t, k.matched y t → y ∈ k.event := by
    filter_upwards [k.F.typical hs hp hc,k.F.at_joining hs hp hc k.lists k.realized] with y hy ht t h
    have hv := k.matched_view hy h .first
    exact (ht Components.Order.natural t.1 hv.1 hv.2).mp
      ((k.F.all_orders hy.accurate _ _).mpr ⟨t,h.1,rfl⟩)
  have hd (n) : (A.triple P).law.restrict (k.tuples.domain n) =
      ((A.triple P).law.restrict k.event).restrict (k.tuples.domain n) := by
    rw [Measure.restrict_restrict (k.tuples.domain_meas n)]
    apply Measure.restrict_congr_set
    filter_upwards [he] with y hy
    apply propext
    exact ⟨fun h => ⟨h,hy _ h.1⟩,fun h => h.1⟩
  unfold Enumeration.lift
  congr 1
  funext n
  rw [Measure.restrict_smul,hd,weighted,ProbabilityTheory.cond,Measure.restrict_smul]
  rfl

variable {d : Three A.X} (h : Good A P d)

abbrev matrixScale := k.weight⁻¹ • h.matrixLaw

theorem row_full (i : Position) : ∀ᵐ v ∂k.matrixScale h, (k.rowEntries i).Full v := by
  refine Measure.ae_smul_measure ?_ _
  have hr : MeasurePreserving (row i) h.matrixLaw (A.triple P).law := (h.project i).joining P
  filter_upwards [hr.quasiMeasurePreserving.ae (k.F.covers Components.Order.natural).2] with v hv
  exact fun t ht => hv t ht.1

theorem project_row (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (i : Position) :
    MeasurePreserving (Prod.map (row i) id) ((k.rowEntries i).lift (k.matrixScale h))
      (k.tuples.lift k.weighted) := by
  rw [← k.all_matches hs hp hc]
  have hr : MeasurePreserving (row i) h.matrixLaw (A.triple P).law := (h.project i).joining P
  refine Enumeration.lift_preserving (hr.smul_measure k.weight⁻¹) measurable_id (k.row_full h i) ?_ ?_
  · refine Measure.ae_smul_measure ?_ _
    filter_upwards [(k.F.covers Components.Order.natural).2] with y hy
    exact fun t ht => hy t ht.1
  exact Eventually.of_forall fun _ => ⟨fun _ ht => ht,fun _ _ _ _ he => he,fun t ht => ⟨t,ht,rfl⟩⟩

theorem change_rows (hs : ∀ᵐ v ∂h.matrixLaw, k.Square v) (i j : Position) :
    MeasurePreserving (fun p => (p.1,k.follow i j p.1 p.2)) ((k.rowEntries i).lift (k.matrixScale h))
      ((k.rowEntries j).lift (k.matrixScale h)) :=
  Enumeration.lift_map (MeasurePreserving.id _) (k.follow_meas i j)
    (k.row_full h i) (k.row_full h j) (Measure.ae_smul_measure (hs.mono fun _ s => k.row_corresponds i j s) _)

end Kind
end Pythagorean.Codes

