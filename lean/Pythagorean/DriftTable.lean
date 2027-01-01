import Pythagorean.DriftTone
import Pythagorean.DriftEntries
import Pythagorean.DriftApprox

/-!
# Joint rectangle tests for the drift-corrected differences
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Deviations Bands CompactCharacters Cube Filter
open scoped Topology Classical

variable {k : ℕ} {B : ℝ} {ι : Type} {U : ι → D → ℝ}

abbrev Slots (k : ℕ) := Four × Index k

def table (L : Eight → Lattice) {V : D → ℝ} (s : Split V k B) (C : Four → ℝ)
    (γ : Index k → ℝ) (z : Lattice) : UnitAddTorus (Slots k) :=
  fun r => wrap (corrected s C γ (inputs L z) r.1 r.2)

theorem corrected_modes (P : Ultrafilter ι) (A : Projection) (L : Eight → Lattice)
    (s : ∀ n, Split (U n) k B) (C : ι → Four → ℝ) :
    ∃ γ : Index k → ℝ, ∀ r : Slots k, Mode P A L
      (fun n z => AddCircle.toCircle (table L (s n) (C n) γ z r)) := by
  choose γ h using fun i : Index k =>
    remove_power P A L (fun n => (s n).coord i) (fun n => (s n).integral_coord i)
  refine ⟨γ,?_⟩
  rintro ⟨j,i⟩
  let f := fun (r : Four) n (z : Lattice) => offset (C n) i r +
    ((s n).coord i (inputs L z (r,false)) - γ i * Local.arch (inputs L z (r,false))) +
    ((s n).coord i (inputs L z (r,true)) - γ i * Local.arch (inputs L z (r,true)))
  have hf (r : Four) : RealMode P A L (f r) :=
    ((RealMode.const P A L (fun n => offset (C n) i r)).add (h i (r,false))).add (h i (r,true))
  have he : (fun n z => corrected (s n) (C n) γ (inputs L z) j i) =
      fun n z => f j n z - f base n z := by
    funext n z
    simp only [corrected,logs,original,delta,entry,Pi.zero_apply,f]
    ring
  change RealMode P A L (fun n z => corrected (s n) (C n) γ (inputs L z) j i)
  rw [he]
  exact (hf j).sub (hf base)

theorem table_tests {L : Eight → Lattice} {P : Ultrafilter ι} {N : ι → ℕ}
    (hs : Structure) (hL : Separate L) (ho : Oblique L)
    (hn : ∀ n, 0 < N n) (ht : Tendsto N P atTop)
    (s : ∀ n, Split (U n) k B) (C : ι → Four → ℝ) :
    ∃ γ : Index k → ℝ, ∀ (R : ι → Rect) (f : C(UnitAddTorus (Slots k),ℂ)),
      Tests P N L R (fun n => table L (s n) (C n) γ) f := by
  obtain ⟨A⟩ := exists_projection
  obtain ⟨γ,hγ⟩ := corrected_modes P A L s C
  exact ⟨γ,test_rectangle hγ hs hL ho hn ht⟩

end Pythagorean.Drift

