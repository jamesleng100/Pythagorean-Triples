import Pythagorean.ExtractGroup
import Pythagorean.ExtractCenter
import Pythagorean.ExtractSignal

/-!
# A detected middle label in the same transport group as the first label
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

open Sieve

variable {f : A.X → ℝ} {w : Cross.Space A.μ} {C : Set A.X}

theorem last_label (i : l.Index) (t : Lines.Transport A) (hf : Integrable f A.μ)
    (hw : ⇑w =ᵐ[A.μ] fun x => (f x:ℂ)) (hC : MeasurableSet C) {r s : Piece A.μ A.closed.1}
    (hS : s.S ⊆ (l.pieces i).S) (he : s.φ = (l.pieces i).φ)
    (hv : ∀ x ∈ s.S, (l.pieces i).coef w x ≠ 0)
    (ht : ∀ᵐ x ∂A.μ, x ∈ (l.pieces i).S → ∃ v : t.A,
      UnitMultiple ((l.pieces i).line x) ((entry t v).line x))
    (hn : Extraction.form (A.triple P).law C r.value s.value ≠ 0) :
    ∃ (z : t.A) (E : Set A.X) (hE : MeasurableSet[A.U] E),
      Extraction.form (A.triple P).law C r.value ((entry t z).cut E hE).value ≠ 0 ∧
      ¬ Centered A.μ (onePhase A.U (t.F z)) f := by
  let Z := {z : t.A // ¬ Centered A.μ (onePhase A.U (t.F z)) f}
  let p (z : Z) := entry t z.val
  haveI : Countable Z := by unfold Z; infer_instance
  obtain ⟨a,ha⟩ := mid_test (A.triple P) hC r.disk
  have hn' : ⟪a,s.vec⟫_ℂ ≠ 0 := by
    rw [ha]
    intro h
    exact hn ((form_congr (A.triple P) C EventuallyEq.rfl s.vec_ae).symm.trans h)
  have hc : ∀ᵐ x ∂A.μ, x ∈ s.S → ∃ z : Z, x ∈ (p z).S ∧ UnitMultiple (s.line x) ((p z).line x) := by
    filter_upwards [ht,ae_all_iff.mpr fun z => (entry t z).detected_ae hf hw] with x hx hz hs
    obtain ⟨v,hv'⟩ := hx (hS hs)
    have hh : (entry t v).coef w x ≠ 0 :=
      fun he' => hv x hs ((l.pieces i).coef_transfer _ _ hv' he')
    have hq : s.line x = (l.pieces i).line x := by
      apply Lp.ext
      exact (circ_apply s.meas).trans ((EventuallyEq.of_eq (congrArg
        (fun g : A.X → Circle => fun y => (g y:ℂ)) he)).trans (circ_apply (l.pieces i).meas).symm)
    rw [hq]
    exact ⟨⟨v,hz v (Set.mem_univ _) hh⟩,Set.mem_univ _,hv'⟩
  obtain ⟨z,E,hE,hh⟩ := select_inside p hn' hc
  refine ⟨z.val,E,hE,?_,z.property⟩
  intro he'
  exact hh ((ha _).trans ((form_congr (A.triple P) C EventuallyEq.rfl
    ((p z).cut E hE).vec_ae).trans he'))

include l in
theorem pair (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (hf : Integrable f A.μ) (hb : ∀ᵐ x ∂A.μ, |f x| ≤ 1)
    (ht : Survives A.T weights P f) :
    ∃ (t : Lines.Transport A) (x z : t.A), PairSignal A.T weights P (t.F x) (t.F z) A.U ∧
      ¬ Centered A.μ (onePhase A.U (t.F z)) f := by
  obtain ⟨B,C,w,hB,hC,hw,hn⟩ := survival (A.lim P) hf hb ht
  obtain ⟨i,s,he,hS,hv,hn'⟩ := l.middle_section hs hp hc hB hC hn
  obtain ⟨t,x,E,hE,hx,hh⟩ := l.left_label hs hp hc hB hC i he hS hn'
  obtain ⟨z,G,hG,hz,hd⟩ := l.last_label i t hf hw hC hS he hv hh hx
  exact ⟨t,x,z,pair_signal (A.lim P) A.closed.2.1 ((entry t x).cut E hE)
    ((entry t z).cut G hG) hC hz,hd⟩

end Library

end Pythagorean.Codes

