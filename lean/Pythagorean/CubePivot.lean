import Pythagorean.CubeCell
import Pythagorean.CubeReplace

/-!
# Replacing one slot inside a fixed lattice congruence class
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset Gaussian
open scoped Topology

variable {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ} {Q : ℕ} {L : Eight → Lattice}

def planeData (P : Ultrafilter ι) (N : ι → ℕ)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (χ : ι → D →* Circle) : PrimeScale.Data ι Circle where
  P := P
  N k := (↑(2*N k:ℕ):ℝ)
  positive k := by have := hn k; positivity
  unbounded := tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
    (show ∀ k, N k ≤ 2*N k by intro k; omega) ht)
  η := χ

def total (L : Eight → Lattice) (r : Plane Q) (n : ℕ) (χ : Eight → D →* Circle) :=
  cellSum L r n χ / (scale n : ℂ)

theorem Structure.pivot (h : Structure) (hL : Separate L) (r : Plane Q)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (i : Eight) (χ ψ : ι → Eight → D →* Circle) (he : ∀ k j, j ≠ i → χ k j = ψ k j)
    (ho : ∀ k, ψ k i = 1) {c : ℂ}
    (hu : Signal.Flat (planeData P N hn ht (fun k => χ k i)) c) :
    Tendsto (fun k => total L r (N k) (χ k) - c * total L r (N k) (ψ k)) P (𝓝 0) := by
  have ha := Separate_nonzero hL i
  obtain ⟨F⟩ := frame_exists ha
  refine Metric.tendsto_nhds.mpr fun ε heps => ?_
  have hd := h.replace ht (fun _ => rfl) hu ha (F.separated hL) heps
  filter_upwards [hd] with k hk
  have hs := hk (F.sides r (N k) (ψ k)) (fun j _ => F.sides_bound _ _ _ j)
  simp only [dist_zero_right,total,← mul_div_assoc,← sub_div,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (scale_pos _)]
  rw [div_lt_iff₀ (scale_pos _),F.cell_corr r (N k) (χ k) (ψ k) (he k),
    F.cell_corr r (N k) (ψ k) (ψ k) (fun _ _ => rfl),ho]
  exact hs

end Pythagorean.Cube

