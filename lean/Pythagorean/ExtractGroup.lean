import Pythagorean.ExtractLeft
import Pythagorean.ExtractMiddle

/-!
# A single first label paired with the chosen middle section
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

open Lines Extraction
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable [Nonempty A.X]

namespace Library

variable (l : Library A P)

def entry (t : Lines.Transport A) (z : t.A) : Piece A.μ A.closed.1 where
  φ := t.F z
  meas := t.line.entry z
  S := Set.univ
  known := MeasurableSet.univ

theorem partners (i : l.Index) : ∃ t : (l.covers i.1).I → Lines.Transport A,
    (∀ᵐ x ∂A.μ, ∀ c, l.F.layer i.1.val x c →
      ∃ j, ∃ z : (t j).A,
        UnitMultiple (vector (state A x) c) ((entry (t j) z).line x)) ∧
    ∀ j, ∀ᵐ x ∂A.μ, x ∈ (l.pieces i).S → ∃ z : (t j).A,
      UnitMultiple ((l.pieces i).line x) ((entry (t j) z).line x) := by
  let d := l.covers i.1
  choose t ht using fun j => d.paired j i.2
  refine ⟨t,?_,fun j => (ht j).mono fun x hx => hx.2⟩
  filter_upwards [d.full,ae_all_iff.mpr ht,ae_all_iff.mpr fun j => (d.s j).known_line]
    with x hx hy hz c hc
  obtain ⟨j,hj,rfl⟩ := hx _ hc
  obtain ⟨z,hz'⟩ := (hy j).1 hj
  rw [hz j] at hz'
  exact ⟨j,z,hz'⟩

variable {B C : Set A.X}

theorem left_label (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (i : l.Index) {s : Piece A.μ A.closed.1}
    (he : s.φ = (l.pieces i).φ) (hS : s.S ⊆ (l.pieces i).S)
    (hn : Extraction.form (A.triple P).law C (flag B) s.value ≠ 0) :
    ∃ (t : Lines.Transport A) (z : t.A) (E : Set A.X) (hE : MeasurableSet[A.U] E),
      Extraction.form (A.triple P).law C ((entry t z).cut E hE).value s.value ≠ 0 ∧
      ∀ᵐ x ∂A.μ, x ∈ (l.pieces i).S → ∃ v : t.A,
        UnitMultiple ((l.pieces i).line x) ((entry t v).line x) := by
  obtain ⟨t,ht,hu⟩ := l.partners i
  let D := Σ j, (t j).A
  let p (z : D) := entry (t z.1) z.2
  haveI : Countable D := by unfold D; infer_instance
  obtain ⟨a,ha⟩ := left_test (A.triple P) hC s.disk
  have hz (w : Cross.Space A.μ) (hw : Orth p w) : ⟪a,w⟫_ℂ = 0 := by
    rw [ha]
    refine l.left_zero hC i he hS ?_ hs hp hc
    filter_upwards [sample_cover hw,ht] with x hx hv
    obtain ⟨u,he',ho⟩ := hx
    refine ⟨u,he',fun c hc' => ?_⟩
    obtain ⟨j,z,hz⟩ := hv c hc'
    exact ho _ ⟨⟨j,z⟩,Set.mem_univ _,hz⟩
  have h : ⟪a,event A.μ hB⟫_ℂ ≠ 0 := by
    rw [ha]
    intro h
    exact hn ((form_congr (A.triple P) C (event_apply hB) EventuallyEq.rfl).symm.trans h)
  obtain ⟨⟨j,z⟩,E,hE,hv⟩ := Extraction.select p h (fun u _ _ hu _ => hz u hu)
  refine ⟨t j,z,E,hE,?_,hu j⟩
  intro h'
  exact hv ((ha _).trans ((form_congr (A.triple P) C
    (((entry (t j) z).cut E hE).vec_ae) EventuallyEq.rfl).trans h'))

end Library

end Pythagorean.Codes

