import Pythagorean.BandNormalize
import Pythagorean.LineCriterion

/-!
# The normalized one-scale estimate suffices for the full additive input
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Infinitesimal Filter Finset
open scoped Classical Topology

variable {p q N : ℕ} {t : Turn p} {u : Turn q} {U : D → ℝ} {c c' : Bool → ℝ}
    {τ : ℝ}

theorem row_subset (t : Turn p) (u : Turn q) (U : D → ℝ) (c c' : Bool → ℝ) (N : ℕ) :
    (Gaussian.box N).filter (closeRows t u U c c' N) ⊆ sample (forms t u) N := by
  intro z hz
  obtain ⟨hz,ht,hu,_⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,inside_forms t u ht hu⟩

theorem restrict_rows (ht : 0 < τ) (hne : p ≠ q) :
    hits (Gaussian.box N) (closeRows t u U c c' N) ≤
      hits ((Gaussian.box N).filter (closeRows t u U c c' N))
        (Interior (forms t u) τ N) + 32*τ * scale N := by
  let E := (Gaussian.box N).filter (closeRows t u U c c' N)
  let P := Interior (forms t u) τ N
  have he : (E.card:ℝ) = hits E P + hits E (fun z => ¬P z) := by
    rw [← hits_full (p := fun _ => True) (fun _ _ => trivial)]
    exact hits_add (fun z _ => iff_of_true trivial (em _)) (fun _ _ hp h => h hp)
  have hh := hits_mono (row_subset t u U c c' N) (p := fun z => ¬P z)
    (q := fun z => ¬P z) (fun _ _ h => h)
  rw [hits_filter]
  exact he.trans_le (add_le_add le_rfl (hh.trans (boundary_count (independent t u hne) N ht)))

theorem OneScale.interior (h : OneScale) (hs : Cube.Structure)
    (t : Turn p) (u : Turn q) (hne : p ≠ q) (l : ℕ) (ht : 0 < τ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (U : D → ℝ) (c c' : Bool → ℝ), bounded U l →
      hits ((Gaussian.box N).filter (closeRows t u U c c' N))
        (Interior (forms t u) τ N) < δ * scale N := by
  have hm := margin_pos ht
  have hL := independent t u hne
  obtain ⟨γ,hγ,ha⟩ := annulus hs hL (Cube.oblique_forms t u) l hd hm
  have ho := h t u hne l τ (max 1 (612 / margin τ)) γ ht (le_max_left _ _) hγ
  have he : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ha,ho,eventually_gt_atTop 0,
    he.eventually (gt_mem_nhds (by positivity : 0 < margin τ / 24))] with N ha' ho' hn he'
  intro U c c' hb
  let L := forms t u
  let C := offsets c c'
  let E := ((Gaussian.box N).filter (closeRows t u U c c' N)).filter (Interior L τ N)
  have hE : E ⊆ sample L N := (filter_subset _ _).trans (row_subset t u U c c' N)
  have hf (z) (hz : z ∈ E) : Fits (margin τ) (2*tolerance N) (entry U C (inputs L z)) := by
    obtain ⟨hz,hi⟩ := mem_filter.mp hz
    have hr := (mem_filter.mp hz).2
    obtain ⟨hp,hw⟩ := rows_fit hr
    exact ⟨hp,t.slope z,u.slope z,safe_pair t u hn ht hr.1 hr.2.1 hi,hw⟩
  rw [hits_filter]
  by_contra! hbig
  obtain ⟨R,F,hR,hF,hsize,hwidth⟩ :=
    ha' U C (2*tolerance N) E hb hE hbig (by linarith only [he']) hf
  have hh := ho' (fun x => U x/R) (fun j => C j/R) (shrink_bounded hb R)
  rw [hits_filter] at hh
  apply hh.not_ge
  refine hsize.trans (Nat.cast_le.mpr (card_le_card fun z hz => ?_))
  obtain ⟨hz',hi⟩ := mem_filter.mp (hF hz)
  obtain ⟨hl,hu⟩ := hwidth z hz
  exact mem_filter.mpr ⟨hE (hF hz),normalize hR hi hl hu (rows_fit (mem_filter.mp hz').2).2⟩

theorem OneScale.additive_lines (h : OneScale) (hs : Cube.Structure) : AdditiveLines := by
  intro p q t u hne l U hb c c'
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht : 0 < ε/64 := by positivity
  filter_upwards [h.interior hs t u hne l ht (half_pos he)] with N hn
  have hh := (restrict_rows (U := U N) (c := c N) (c' := c' N) (N := N) ht hne).trans_lt
    (add_lt_add_of_lt_of_le (hn _ _ _ (hb N)) le_rfl)
  simp only [Real.dist_eq,sub_zero,← hits_eq]
  rw [abs_of_nonneg (div_nonneg (hits_nonneg _ _) (scale_pos _).le),div_lt_iff₀ (scale_pos _)]
  linarith only [hh]

end Pythagorean.Bands

