import Pythagorean.CodeClassify

/-!
# Reading one membership coordinate at a typical component

Take one base-measurable section of the list. The type and the
section are unchanged by sampling over the same base. This allows
a conclusion about the conditional probability of membership to
be read as actual membership on the sampled triple.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


variable {g : A.X → Name} {v : A.X} {e : Name}

theorem sampled_type {ν : Measure (Three A.X)} [IsProbabilityMeasure ν] {i : Position}
    (hi : MeasurePreserving i.view ν A.μ) (hg : Measurable[A.U,inferInstance] g) :
    ∀ᵐ x ∂A.μ, ∀ᵐ z ∂slotLaw A.closed.1 ν i x,
      g (i.view z) = g x ∧ F.tag (i.view z) (g (i.view z)) = F.tag x (g x) ∧
        (F.settled (i.view z) (g (i.view z)) ↔ F.settled x (g x)) := by
  have he := slot_same A.closed.1 hi (K := state A)
    (fun _ h => mass_meas A.closed.1 (sample_meas h))
  have hm : Measurable[A.U.comap (i.view (X := A.X)),inferInstance] (g ∘ i.view) :=
    hg.comp (Measurable.of_comap_le le_rfl)
  have hh : ∀ᵐ x ∂A.μ, ∀ᵐ z ∂slotLaw A.closed.1 ν i x, g (i.view z) = g x := by
    refine transfer_ae hi ?_
    filter_upwards [known (μ := ν) (observed A.closed.1 i) hm] with t ht
    rw [slot_at]
    exact ht
  filter_upwards [hh,he] with x hx hy
  filter_upwards [hx,hy] with z hz hv
  exact ⟨hz,by rw [hz]; exact F.tag_on_state hv (g x)⟩

theorem section_decision (a : Components.Order) (v : A.X) (e : Name)
    (hg : Measurable g) :
    ∀ᵐ d ∂(A.triple P).law, ∀ᵐ x ∂A.μ,
      F.settled x (g x) → F.tag x (g x) = F.tag v e →
        ∀ᵐ z ∂given A P a.i (d,x), F.available a z (g x) ↔ F.belongs a v e d := by
  let R (x : A.X) (d : Three A.X) :=
    F.settled x (g x) → F.tag x (g x) = F.tag v e →
      ∀ᵐ z ∂given A P a.i (d,x), F.available a z (g x) ↔ F.belongs a v e d
  have hm : MeasurableSet {p : A.X × Three A.X | R p.1 p.2} := by
    unfold R
    refine imp_meas (measurable_fst (F.settled_meas measurable_id hg))
      (imp_meas (measurable_fst (F.tag_single measurable_id hg (F.tag v e))) ?_)
    refine ae_meas (ν := fun p : A.X × Three A.X => given A P a.i (p.2,p.1))
      ((given A P a.i).measurable.comp measurable_swap)
      (p := fun p z => F.available a z (g p.1) ↔ F.belongs a v e p.2) ?_
    have h₁ : MeasurableSet {u : (A.X × Three A.X) × Three A.X | F.available a u.2 (g u.1.1)} :=
      F.available_meas a measurable_snd (hg.comp measurable_fst.fst)
    have h₂ : MeasurableSet {u : (A.X × Three A.X) × Three A.X | F.belongs a v e u.1.2} :=
      F.belongs_meas a measurable_const measurable_const measurable_fst.snd
    simp only [iff_iff_implies_and_implies]
    exact (imp_meas h₁ h₂).inter (imp_meas h₂ h₁)
  refine (Measure.ae_ae_comm hm).mp (Eventually.of_forall fun x => ?_)
  by_cases h : F.settled x (g x) ∧ F.tag x (g x) = F.tag v e
  · filter_upwards [h.1 a,F.tag_eq_iff.mp h.2 a] with d hd ht _ _
    rcases hd with hd|hd
    · exact hd.mono fun _ hz => iff_of_true hz (ht.mp hd)
    exact hd.mono fun _ hz => iff_of_false hz (mt ht.mpr (F.not_both hd))
  exact Eventually.of_forall fun _ hs ht => (h ⟨hs,ht⟩).elim

theorem reassemble_decision {d : Three A.X} (a : Components.Order)
    (hi : MeasurePreserving a.i.view (column A P d) A.μ)
    (hg : Measurable[A.U,inferInstance] g)
    (h : ∀ᵐ x ∂A.μ, F.settled x (g x) → F.tag x (g x) = F.tag v e →
      ∀ᵐ z ∂given A P a.i (d,x), F.available a z (g x) ↔ F.belongs a v e d) :
    ∀ᵐ z ∂column A P d, F.settled (a.i.view z) (g (a.i.view z)) →
      F.tag (a.i.view z) (g (a.i.view z)) = F.tag v e →
        (F.available a z (g (a.i.view z)) ↔ F.belongs a v e d) := by
  have hm : Measurable (g ∘ a.i.view) := (hg.mono A.closed.1 le_rfl).comp (view_meas a.i)
  refine reassemble A.closed.1 hi ?_ ?_
  · refine imp_meas (F.settled_meas (view_meas a.i) hm)
      (imp_meas (F.tag_single (view_meas a.i) hm (F.tag v e)) ?_)
    simp only [iff_iff_implies_and_implies]
    exact (imp_meas (F.available_meas a measurable_id hm) (MeasurableSet.const _)).inter
      (imp_meas (MeasurableSet.const _) (F.available_meas a measurable_id hm))
  filter_upwards [F.sampled_type hi hg,h,posterior_eq (column A P) A.μ A.closed.1 a.i hi]
    with x hx ht he
  by_cases hs : F.settled x (g x) ∧ F.tag x (g x) = F.tag v e
  · have hd := ht hs.1 hs.2
    unfold given at hd
    rw [he] at hd
    filter_upwards [hx,hd] with z hz hv _ _
    rw [hz.1]
    exact hv
  filter_upwards [hx] with z hz h₁ h₂
  exact (hs ⟨hz.2.2.mp h₁,hz.2.1.symm.trans h₂⟩).elim

end Catalogue
end Pythagorean.Codes

