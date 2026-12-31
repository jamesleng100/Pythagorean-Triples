import Pythagorean.CubeTelescope
import Pythagorean.PrincipalPortion

/-!
# The moving-factor comparison on each fixed congruence class

Both sides are weighted by the empirical mass of the class. This also
covers empty classes and cells of vanishing density.
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset Gaussian Principal Sieve
open scoped Topology

variable {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ} {Q : ℕ} {L : Eight → Lattice}

theorem total_one (L : Eight → Lattice) (r : Plane Q) (N : ℕ) :
    total L r N 1 = ((points L r N).card : ℂ) / (scale N:ℂ) := by
  simp [total,cellSum]

theorem total_one_bound (L : Eight → Lattice) (r : Plane Q) (N : ℕ) :
    ‖total L r N 1‖ ≤ 4 := by
  rw [total_one,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (scale_pos N),div_le_iff₀ (scale_pos N)]
  exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (region_card L N)

def intervalMean (N : ℕ) (χ : D →* Circle) :=
  cmean fun n : Interval N => (χ (posNat n.val):ℂ)

theorem interval_mean (N : ℕ) (χ : D →* Circle) :
    intervalMean N χ = Signal.average (↑(2*N:ℕ)) (phaseAt χ) := by
  rw [intervalMean,cmean,Finset.sum_coe_sort _ (fun n => (χ (posNat n):ℂ)),
    Fintype.card_coe,Signal.average]
  simp only [PrimeScale.interval,Nat.card_Icc,Nat.floor_natCast,Nat.add_sub_cancel,
    Complex.ofReal_natCast,phaseAt]

def error (L : Eight → Lattice) (r : Plane Q) (N : ℕ) (χ : Eight → D →* Circle) :=
  total L r N χ - (∏ j, intervalMean N (χ j)) * total L r N 1

theorem Structure.moving (h : Structure) (hL : Separate L) (r : Plane Q)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (χ : ι → Eight → D →* Circle)
    (hχ : ∀ i, Signal.TendsOne (planeData P N hn ht (fun k => χ k i))) :
    Tendsto (fun k => error L r (N k) (χ k)) P (𝓝 0) := by
  choose c hc hu using fun j => (hχ j).flat
  have hs := h.product_limit hL r hn ht χ c hu
  have hm (j) : Tendsto (fun k => intervalMean (N k) (χ k j)) P (𝓝 (c j)) := by
    refine (hc j 0).congr' (Eventually.of_forall fun k => ?_)
    rw [interval_mean]
    simp only [PrimeScale.Data.length,planeData,Real.exp_zero,one_mul]
  have hh := (tendsto_finsetProd univ (fun j _ => hm j)).const_sub (∏ j, c j)
  rw [sub_self] at hh
  have hz : Tendsto (fun k => ((∏ j, c j) - ∏ j, intervalMean (N k) (χ k j)) *
      total L r (N k) 1) P (𝓝 0) := by
    have he := hh.norm.mul_const 4
    rw [norm_zero,zero_mul] at he
    refine squeeze_zero_norm (fun k => ?_) he
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (total_one_bound _ _ _) (norm_nonneg _)
  have hl := hs.add hz
  rw [add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun k => ?_)
  unfold error
  ring

end Pythagorean.Cube

