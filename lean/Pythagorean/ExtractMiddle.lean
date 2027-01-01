import Pythagorean.ExtractLibrary
import Pythagorean.ExtractSurvival

/-!
# The original test selects one common middle line on a part of its support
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

include hs hp hc

theorem middle_zero (hB : MeasurableSet B) (hC : MeasurableSet C) (hw : Orth l.pieces w) :
    Extraction.form (A.triple P).law C (flag B) w = 0 := by
  rw [form_average (A.triple P) (A.Q_le P) hC (disk_mem (flag_disk hB)) (Lp.memLp w)]
  apply integral_eq_zero_of_ae
  filter_upwards [regular_fibre A hs hp,exact_annihilator hs hp hc middle,
    (A.triple P).snd.quasiMeasurePreserving.ae (sample_cover hw),l.on_joining hs hp hc]
    with y hy ht hu hv
  obtain ⟨u,he,ho⟩ := hu
  have ha : u ∈ (tested (fibre A P y) (states A y) middle)ᗮ :=
    ht u fun f e => ho _ (hv f e)
  exact test_zero hy hC (disk_mem (flag_disk hB)) ha he

theorem middle_section (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hn : Extraction.form (A.triple P).law C (flag B) w ≠ 0) :
    ∃ (i : l.Index) (s : Piece A.μ A.closed.1),
      s.φ = (l.pieces i).φ ∧ s.S ⊆ (l.pieces i).S ∧
      (∀ x ∈ s.S, (l.pieces i).coef w x ≠ 0) ∧
      Extraction.form (A.triple P).law C (flag B) s.value ≠ 0 := by
  obtain ⟨a,ha⟩ := mid_test (A.triple P) hC (flag_disk hB)
  have he (u : Cross.Space A.μ) (hu : Orth l.pieces u) : ⟪a,u⟫_ℂ = 0 :=
    (ha u).trans (l.middle_zero hs hp hc hB hC hu)
  obtain ⟨i,E,hE,ht⟩ :=
    select_retained (l.compatible hs hp hc) (show ⟪a,w⟫_ℂ ≠ 0 by rwa [ha]) he
  let s := ((l.pieces i).retain w).cut E hE
  refine ⟨i,s,rfl,fun _ h => h.1.1,fun _ h => h.1.2,?_⟩
  intro hu
  exact ht ((ha _).trans ((form_congr (A.triple P) C EventuallyEq.rfl s.vec_ae).trans hu))

end Library

end Pythagorean.Codes

