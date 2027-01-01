import Pythagorean.CountingNames

/-!
# Counting each match once and projecting to an arbitrary position
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


open Catalogue

def matched (y : Three A.X) (t : Tuple) : Prop :=
  Ready A P y t ∧ k.F.tag (left y) t.1 = k.τ

theorem match_meas {Y : Type} [n : MeasurableSpace Y] {y : Y → Three A.X} {t : Y → Tuple}
    (hy : Measurable[n,A.Q P] y) (ht : Measurable t) :
    MeasurableSet {w | k.matched (y w) (t w)} :=
  (entry_base Components.Order.natural hy ht).inter
    (k.F.tag_base k.τ ((slot_meas A P .first).comp hy) ht.fst)

def matches : Enumeration (Three A.X) Tuple where
  read := k.F.read Components.Order.natural
  keep := k.matched
  meas := k.F.measurable Components.Order.natural
  check n := k.match_meas (y := fun w : Three A.X => w) (fun _ h => A.Q_le P _ h)
    (k.F.measurable Components.Order.natural n)

theorem matched_view {y : Three A.X} (hy : k.F.Typical y) {t : Tuple} (ht : k.matched y t)
    (i : Position) : k.present (i.view y) (i.view t) :=
  ⟨hy.common t ht.1 i,((hy.preserves t ht.1).2 i .first).trans ht.2⟩

structure Regular (y : Three A.X) : Prop where
  typical : k.F.Typical y
  pairs : Pairs (fibre A P y) (states A y)
  full : ∀ i : Position, k.lines.Full (i.view y)
  test : ∀ a, k.F.memberTest k.τ a y True

theorem Regular.complete {k : Kind A P} {y : Three A.X} (h : k.Regular y) :
    k.matches.Full y := fun t ht => h.typical.covers t ht.1

theorem Regular.fill {k : Kind A P} {y : Three A.X} (h : k.Regular y)
    (i : Position) {c : Name} (hc : k.present (i.view y) c) :
    ∃ t, k.matched y t ∧ i.view t = c := by
  have he : k.present ((leading i).i.view y) c := by rwa [leading_i]
  have hv := (h.test (leading i) c he.1 he.2).mpr trivial
  obtain ⟨t,ht,hh⟩ := (k.F.all_orders h.typical.accurate _ c).mp hv
  rw [leading_i] at hh
  subst c
  exact ⟨t,⟨ht,((h.typical.preserves t ht).2 .first i).trans hc.2⟩,rfl⟩

theorem Regular.corresponds {k : Kind A P} {y : Three A.X} (h : k.Regular y) (i : Position) :
    Enumeration.Corresponds k.matches k.ground y (Ground.mk (i.view y)) i.view := by
  constructor
  · intro t ht
    have he := k.matched_view h.typical ht i
    exact ⟨he,h.full i _ he⟩
  · exact fun _ _ ht ht' he => Legal.eq_of_view h.pairs ht.1 ht'.1 he
  exact fun _ hc => h.fill i hc.1

structure CompatibleLaw (ν : Measure (Three A.X)) : Prop where
  marginal : ∀ i : Position, MeasurePreserving i.view ν A.μ
  regular : ∀ᵐ y ∂ν, k.Regular y

abbrev project (i : Position) (p : Three A.X × Tuple) : Space A := (⟨i.view p.1⟩,i.view p.2)

theorem CompatibleLaw.preserves {k : Kind A P} {ν : Measure (Three A.X)}
    (h : k.CompatibleLaw ν) (i : Position) :
    MeasurePreserving (project i) (k.matches.lift ν) k.ζ :=
  Enumeration.lift_preserving (Ground.wrap.comp (h.marginal i)) (view_meas i)
    (h.regular.mono fun _ hy => hy.complete) (Eventually.of_forall k.ground_full)
    (h.regular.mono fun _ hy => hy.corresponds i)

theorem epoch (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    ∀ᵐ y ∂(A.triple P).law, k.F.active k.τ y → k.Regular y := by
  have he (i : Position) := (i.marginal (A.triple P)).quasiMeasurePreserving.ae k.line_cover
  filter_upwards [k.F.typical hs hp hc,regular_fibre A hs hp,ae_all_iff.mpr he,
    k.F.at_joining hs hp hc k.lists k.realized] with y hy hz ht hw h
  refine ⟨hy,hz,ht,?_⟩
  simpa only [h] using hw

theorem column_compatible (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    ∀ᵐ d ∂(A.triple P).law, k.F.active k.τ d → k.CompatibleLaw (column A P d) := by
  have hi := invariants_le (Components.action A P)
  filter_upwards [good_components A hs hp,passes hi (k.epoch hs hp hc),
    same_kernel (μ := (A.triple P).law) hi] with d hd hy hz h
  refine ⟨hd.marginal,?_⟩
  filter_upwards [hy,hz] with z hv hw
  apply hv
  change column A P z = column A P d at hw
  unfold Catalogue.active
  rw [hw]
  exact h

end Kind
end Pythagorean.Codes

