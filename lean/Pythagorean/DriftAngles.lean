import Pythagorean.DriftAnalytic
import Pythagorean.DriftWindow
import Pythagorean.DriftEntries

/-!
# Cancellation of the common scale in logarithmic differences
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Residues Bands Real
open scoped Classical

variable {p q N : ℕ} {t : Turn p} {u : Turn q} {τ : ℝ} {z : Lattice}

def angle (t : Turn p) (u : Turn q) (r : ℝ) (j : Four) :=
  if j.1 then (if j.2 then secondLog u r else firstLog u r)
  else (if j.2 then secondLog t r else firstLog t r)

theorem first_continuous (t : Turn p) {r : ℝ} (hr : r ∈ Set.Ioo (lower t) (upper t)) :
    ContinuousAt (firstLog t) r := by
  obtain ⟨hy,h⟩ := (inside_iff t _).mp hr
  exact (((ax t).log (hy.trans h)).add ((ay t).log hy)).continuousAt

theorem second_continuous (t : Turn p) {r : ℝ} (hr : r ∈ Set.Ioo (lower t) (upper t)) :
    ContinuousAt (secondLog t) r := by
  obtain ⟨hy,h⟩ := (inside_iff t _).mp hr
  exact (second_analytic t (sub_pos.mpr h) (add_pos (hy.trans h) hy)).continuousAt

theorem angle_continuous (hτ : 0 < τ) {r : ℝ} (hr : r ∈ window t u τ) (j : Four) :
    ContinuousAt (fun x => angle t u x j) r := by
  obtain ⟨h₁,h₂⟩ := window_inside hτ r hr
  rcases j with ⟨a,b⟩
  cases a <;> cases b <;> simp only [angle,Bool.false_eq_true,if_false,if_true]
  · exact first_continuous t h₁
  · exact second_continuous t h₁
  · exact first_continuous u h₂
  exact second_continuous u h₂

theorem rate_continuous (t : Turn p) {r : ℝ} (hr : r ∈ Set.Ioo (lower t) (upper t)) :
    ContinuousAt (rate t) r := by
  obtain ⟨hy,h⟩ := (inside_iff t _).mp hr
  exact (rate_analytic t (hy.trans h)).continuousAt

theorem line_log (hz : z ∈ sample (forms t u) N) (i : Eight) :
    Local.arch (inputs (forms t u) z i) = log (aff (forms t u i) (ray z)) + log z.1 := by
  have hp := axis_pos hz
  obtain ⟨hh,_,he⟩ := line_nat hz i
  have hm : 0 < (dot (forms t u i) z:ℝ) := by
    exact_mod_cast ((Finset.mem_filter.mp hz).2 i).1
  have hx : 0 < aff (forms t u i) (ray z) := by
    rw [dot_scaled _ hp] at hm
    exact pos_of_mul_pos_left hm hp.le
  change log (((posNat (lineNat (forms t u) z i)).val):ℝ) = _
  rw [posNat_val hh,Rat.cast_natCast,← Int.cast_natCast,he,dot_scaled _ hp,
    log_mul hx.ne' hp.ne']

theorem angle_eq (hz : z ∈ sample (forms t u) N) (j : Four) :
    entry Local.arch 0 (inputs (forms t u) z) j = angle t u (ray z) j + 2*log z.1 := by
  rcases j with ⟨a,b⟩
  cases a <;> cases b <;> simp only [Bands.entry,Pi.zero_apply,line_log hz,aff_forms,angle,
    firstLog,secondLog,Bool.false_eq_true,if_false,if_true] <;> ring

theorem logs_eq (hz : z ∈ sample (forms t u) N) :
    logs (inputs (forms t u) z) = delta (angle t u (ray z)) := by
  funext j
  rw [logs,delta,angle_eq hz,angle_eq hz,add_sub_add_right_eq_sub]
  rfl

end Pythagorean.Drift

