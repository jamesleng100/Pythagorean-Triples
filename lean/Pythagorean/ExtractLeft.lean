import Pythagorean.ExtractCases
import Pythagorean.ExtractFreeze
import Pythagorean.ExtractForm

/-!
# Eliminating first tests perpendicular to a specified type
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

variable (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
  {B C : Set A.X} {w : Cross.Space A.μ}

theorem left_zero (hC : MeasurableSet C) (i : l.Index) {s : Piece A.μ A.closed.1}
    (he : s.φ = (l.pieces i).φ) (hS : s.S ⊆ (l.pieces i).S)
    (hu : ∀ᵐ x ∂A.μ, ∃ u : Cross.Space (state A x), ⇑u =ᵐ[state A x] ⇑w ∧
      ∀ c, l.F.layer i.1.val x c → ⟪vector (state A x) c,u⟫_ℂ = 0)
    (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    Extraction.form (A.triple P).law C w s.value = 0 := by
  rw [form_average (A.triple P) (A.Q_le P) hC (Lp.memLp w) (disk_mem s.disk)]
  apply integral_eq_zero_of_ae
  have hm := (A.triple P).snd.quasiMeasurePreserving
  filter_upwards [regular_fibre A hs hp,l.F.partner_or_silent hs hp hc,
    (A.triple P).fst.quasiMeasurePreserving.ae hu,hm.ae l.sound,hm.ae ((l.sec i).freeze s he)]
    with y hy ht hv hl hw
  have hh : MeasurePreserving mid (fibre A P y) (state A (mid y)) := hy.marginal .second
  obtain ⟨u,he',ho⟩ := hv
  by_cases h : mid y ∈ s.S
  · refine (change_middle hh C w (hw.1 h)).trans ?_
    rcases ht _ _ (hl i (hS h)) with ⟨t,hr,hc',hp'⟩ | hz
    · rw [← hc']
      exact match_zero hy hC hr.matched (ho _ hp') he'
    have hm' : MemLp (⇑w) 2 (state A (left y)) := (Lp.memLp u).ae_eq he'
    exact test_zero hy hC hm' hz (vector_ae _ _)
  exact cut_zero hh C w (hw.2 h)

end Library

end Pythagorean.Codes

