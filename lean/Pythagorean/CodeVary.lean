import Pythagorean.CodeVote
import Pythagorean.CodePosterior

/-!
# The zero-one conclusion with the component varying

The order of the null sets matters. The fixed-component result
is moved to the original joining before using Fubini. No
measurability of the construction of a square in its component
is required.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


abbrev given (A : System) [Nonempty A.X] (P : Ultrafilter Five) (i : Position) :=
  posterior (column A P) A.μ A.closed.1 i

def verdict (a : Components.Order) (y : Three A.X) (t : Tuple) (d : Three A.X) : Prop :=
  Decision (given A P a.i (d,left y)) (given A P a.i (d,mid y)) (given A P a.i (d,right y))
    (fun z => F.available a z t.1) (fun z => F.available a z t.2.1)
    (fun z => F.available a z t.2.2)

theorem verdict_meas {Y : Type} [MeasurableSpace Y] {y d : Y → Three A.X} {t : Y → Tuple}
    (a : Components.Order) (hy : Measurable y) (ht : Measurable t) (hd : Measurable d) :
    MeasurableSet {v | F.verdict a (y v) (t v) (d v)} := by
  have hm (k : Position) : Measurable (fun v => given A P a.i (d v,k.view (y v))) :=
    (given A P a.i).measurable.comp (hd.prodMk ((view_meas k).comp hy))
  exact decision_meas (p := fun v z => F.available a z (t v).1)
    (q := fun v z => F.available a z (t v).2.1) (r := fun v z => F.available a z (t v).2.2)
    (hm .first) (hm .second) (hm .third)
    (F.available_meas a measurable_snd (ht.fst.comp measurable_fst))
    (F.available_meas a measurable_snd (ht.snd.fst.comp measurable_fst))
    (F.available_meas a measurable_snd (ht.snd.snd.comp measurable_fst))

theorem verdict_on_rows (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (a : Components.Order) :
    ∀ᵐ d ∂(A.triple P).law, ∀ᵐ y ∂(A.triple P).law, ∀ t, Ready A P y t → F.verdict a y t d := by
  filter_upwards [crossings A hs hp hc,F.accurate hs hp] with d hd ha
  obtain ⟨h,he⟩ := hd
  have ht : ∀ᵐ x ∂A.μ, given A P a.i (d,x) = slotLaw A.closed.1 (column A P d) a.i x :=
    posterior_eq (column A P) A.μ A.closed.1 a.i (h.marginal a.i)
  have hm (k : Position) : ∀ᵐ y ∂(A.triple P).law,
      given A P a.i (d,k.view y) = slotLaw A.closed.1 (column A P d) a.i (k.view y) :=
    (k.marginal (A.triple P)).quasiMeasurePreserving.ae ht
  filter_upwards [F.row_vote h hs hp hc he ha a,ae_all_iff.mpr hm] with y hy hv t hh
  unfold verdict
  rw [show left y = Position.first.view y from rfl,show mid y = Position.second.view y from rfl,
    show right y = Position.third.view y from rfl,hv .first,hv .second,hv .third]
  exact hy t hh

theorem verdict_on_matches (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) :
    ∀ᵐ y ∂(A.triple P).law, ∀ t, Ready A P y t → ∀ a, ∀ᵐ d ∂(A.triple P).law,
      F.verdict a y t d := by
  let b := Components.Order.natural
  have ht (a : Components.Order) (n : ℕ) : ∀ᵐ y ∂(A.triple P).law, ∀ᵐ d ∂(A.triple P).law,
      Ready A P y (F.read b n y) → F.verdict a y (F.read b n y) d := by
    have hm : MeasurableSet {p : Three A.X × Three A.X | Ready A P p.1 (F.read b n p.1) →
        F.verdict a p.1 (F.read b n p.1) p.2} :=
      imp_meas (measurable_fst (F.legal_meas b n))
        (F.verdict_meas a measurable_fst ((F.measurable b n).comp measurable_fst) measurable_snd)
    refine (Measure.ae_ae_comm hm).mpr ?_
    filter_upwards [F.verdict_on_rows hs hp hc a] with d hd
    exact hd.mono fun _ hy => hy _
  filter_upwards [(F.covers b).2,ae_all_iff.mpr fun a => ae_all_iff.mpr (ht a)] with y hy hz t hh a
  obtain ⟨n,hn⟩ := hy t hh
  subst t
  exact (hz a n).mono fun _ hv => hv hh

end Catalogue
end Pythagorean.Codes

