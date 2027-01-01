import Pythagorean.DriftRect

/-!
# A centred rectangle count for every lattice class
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Finset Cube Filter
open scoped Topology Classical

def phaseProduct (L : Eight → Lattice) (χ : Eight → D →* Circle) (z : Lattice) :=
  ∏ i, (χ i (inputs L z i):ℂ)

namespace Rect

variable {L : Eight → Lattice} {Q : ℕ}

def share (R : Rect) (L : Eight → Lattice) (N : ℕ) :=
  ((R.cut L N).card:ℝ) / (sample L N).card

def trial (R : Rect) (L : Eight → Lattice) (N : ℕ) (r : Plane Q) (χ : Eight → D →* Circle) :=
  ∑ z ∈ R.part L N r, phaseProduct L χ z

def gap (R : Rect) (L : Eight → Lattice) (N : ℕ) (r : Plane Q) (χ : Eight → D →* Circle) :=
  (R.trial L N r χ - R.share L N * (whole N).trial L N r χ) / (scale N:ℂ)

theorem share_bound (R : Rect) (L : Eight → Lattice) (N : ℕ) :
    0 ≤ R.share L N ∧ R.share L N ≤ 1 := by
  exact ⟨by unfold share; positivity,
    div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)⟩

theorem share_card (R : Rect) (L : Eight → Lattice) (N : ℕ) :
    R.share L N * ((sample L N).card:ℝ) = (R.cut L N).card := by
  by_cases h : (sample L N).card = 0
  · simp [share,cut,card_eq_zero.mp h]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)

theorem gap_one (R : Rect) (L : Eight → Lattice) (N : ℕ) (r : Plane Q) :
    R.gap L N r 1 =
    ((R.count L N r - R.share L N * (whole N).count L N r:ℝ):ℂ) := by
  simp only [gap,trial,phaseProduct,Pi.one_apply,MonoidHom.one_apply,Circle.coe_one,
    prod_const_one,sum_const,nsmul_eq_mul,mul_one,count]
  push_cast
  ring

theorem sum_gap [NeZero Q] (R : Rect) (L : Eight → Lattice) (N : ℕ) :
    ∑ r : Plane Q, R.gap L N r 1 = 0 := by
  have he (A : Rect) : ∑ r : Plane Q, A.trial L N r 1 = (A.cut L N).card := by
    rw [show (∑ r : Plane Q, A.trial L N r 1) =
      ∑ z ∈ A.cut L N, phaseProduct L 1 z from Residues.sum_classes _ _ _]
    simp [phaseProduct]
  simp only [gap,← sum_div,sum_sub_distrib,← mul_sum,he,full]
  have hh := congrArg (fun x : ℝ => (x:ℂ)) (R.share_card L N)
  push_cast at hh
  rw [hh,sub_self,zero_div]

variable {ι : Type} {F : Filter ι} {N : ι → ℕ}

theorem gap_diff (hn : Tendsto N F atTop) (R : ι → Rect) (hL : Separate L)
    (r s : Plane Q) :
    Tendsto (fun k => (R k).gap L (N k) r 1 - (R k).gap L (N k) s 1) F (𝓝 0) := by
  have h₁ := rect_diff hn R hL r s
  have h₂ := rect_diff hn (fun k => whole (N k)) hL r s
  have hu : Tendsto (fun k => (R k).share L (N k) *
      ((whole (N k)).count L (N k) r - (whole (N k)).count L (N k) s)) F (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [Metric.tendsto_nhds.mp h₂ ε he] with k hk
    obtain ⟨h,h'⟩ := (R k).share_bound L (N k)
    rw [dist_zero_right,norm_mul,Real.norm_eq_abs,abs_of_nonneg h]
    rw [dist_zero_right] at hk
    exact (mul_le_of_le_one_left (norm_nonneg _) h').trans_lt hk
  have hh := (Complex.continuous_ofReal.tendsto _).comp (h₁.sub hu)
  rw [sub_zero,Complex.ofReal_zero] at hh
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply,gap_one]
  push_cast
  ring

theorem gap_zero [NeZero Q] (hn : Tendsto N F atTop) (R : ι → Rect) (hL : Separate L)
    (r : Plane Q) :
    Tendsto (fun k => (R k).gap L (N k) r 1) F (𝓝 0) := by
  have ht := tendsto_finsetSum univ (fun s : Plane Q => fun _ => gap_diff hn R hL r s)
  simp only [sum_const_zero,sum_sub_distrib,sum_gap,sum_const,card_univ,nsmul_eq_mul,sub_zero] at ht
  have hh := ht.div_const (Fintype.card (Plane Q):ℂ)
  have hc : (Fintype.card (Plane Q):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [zero_div,mul_div_cancel_left₀ _ hc] using hh

end Rect

end Pythagorean.Drift

