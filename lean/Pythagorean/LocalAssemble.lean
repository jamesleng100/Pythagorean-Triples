import Pythagorean.LocalExperiment
import Pythagorean.LocalDefect
import Pythagorean.PrincipalSignals

/-!
# Experiments from a moving part and two coprime periodic parts
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Filter Pythagorean.Cube
open scoped Classical

variable {Q R : ℕ} [NeZero Q] [NeZero R] {L : Eight → Lattice} {δ η ρ τ : ℝ}
    {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ}
    {G : ι → Type} [∀ k, CommGroup (G k)] {U V : ∀ k, D →* G k}

def accuracy (δ η ρ : ℝ) := min (η/2) (δ*ρ/32 / (8 * (Fintype.card Eight:ℝ)))

theorem accuracy_pos (hd : 0 < δ) (he : 0 < η) (hr : 0 < ρ) :
    0 < accuracy δ η ρ := by unfold accuracy; positivity

theorem accuracy_le (h : τ ≤ accuracy δ η ρ) :
    τ ≤ η/2 ∧ 8 * (Fintype.card Eight:ℝ) * τ ≤ δ*ρ/32 := by
  obtain ⟨hu,hv⟩ := le_min_iff.mp h
  exact ⟨hu,by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hv⟩

theorem experiments (hs : Structure) (hL : Separate L) (h : Q.Coprime R)
    (hd : 0 < δ) (hr : 0 < ρ)
    (ht : 0 ≤ τ) (ht' : 8 * (Fintype.card Eight:ℝ) * τ ≤ δ*ρ/32)
    (hn : ∀ k, 0 < N k) (hg : Tendsto N P atTop) (hv : Moving P V)
    (S : ∀ k, ZMod Q → G k) (W : ∀ k, ZMod R → G k)
    (hw : ∀ k, Independent L (W k) (ρ/2))
    (hf : ∀ k, Fit (N k) (U k) (S k) (model (V k) (W k)) τ) :
    ∀ᶠ k in (P : Filter ι), ∃ X : Experiment L (N k) (count Q) δ ρ (U k),
      X.residual = (fun n => model (V k) (W k) n.val) ∧
        X.shift = fun i => shifts L (S k) (index Q i) := by
  let ε := δ*ρ/32/(count Q:ℝ)
  have hQ : 0 < (count Q:ℝ) := by unfold count; positivity
  have he : 0 < ε := by unfold ε; positivity
  have hc : (count Q:ℝ)*ε ≤ δ*ρ/32 := (mul_div_cancel₀ _ hQ.ne').le
  filter_upwards [hg.eventually (small_mass (Q := Q) hL (by positivity : 0 < δ/8)),
    model_compare hs hL h hn hg hv W hw he] with k hm hl
  exact build_experiment hL hd hr he.le hc ht ht' (hf k) hm hl

end Pythagorean.Residues

