import Pythagorean.DriftRefine
import Pythagorean.CubeTelescope

/-!
# Asymptotic independence of phase products from moving rectangles
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Cube Finset Filter
open scoped Topology Classical

variable {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ} {L : Eight → Lattice}

theorem remove_all (hs : Structure) (hL : Separate L) (ho : Oblique L)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (χ : ι → Eight → Phase)
    (hu : ∀ i, Regular (planeData P N hn ht (fun k => χ k i))) (R : ι → Rect)
    (s : Finset Eight) :
    ∀ Q : ℕ, 0 < Q → ∀ r : Plane Q, Tendsto
      (fun k => (R k).gap L (N k) r (restrictPhases χ s k)) P (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty =>
    intro Q hQ r
    letI : NeZero Q := ⟨hQ.ne'⟩
    have he (k : ι) : restrictPhases χ ∅ k = 1 := by funext j; simp [restrictPhases]
    simp only [he]
    exact Rect.gap_zero ht R hL r
  | @insert i s hi ih =>
    intro Q hQ r
    let X := restrictPhases χ (insert i s)
    let Y := restrictPhases χ s
    have he (k : ι) (j : Eight) (hj : j ≠ i) : X k j = Y k j := by
      simp [X,Y,restrictPhases,hj]
    have hy (k : ι) : Y k i = 1 := by simp [Y,restrictPhases,hi]
    have hx (k : ι) : χ k i = X k i := by simp [X,restrictPhases]
    refine Metric.tendsto_nhds.mpr fun ε heps => ?_
    obtain ⟨B,hB,hd,c,_,hp⟩ :=
      (hu i).cyclic_pivot hs hL ho i (N := N) ht (fun _ => rfl) hQ
        (by positivity : 0 < ε/8)
    letI : NeZero B := ⟨hB.ne'⟩
    let T := Rect.table hd r (L i) c
    have hl : Tendsto (fun k => ∑ j : Plane B, T j * (R k).gap L (N k) j (Y k)) P (𝓝 0) := by
      simpa only [mul_zero,sum_const_zero] using tendsto_finsetSum univ
        (fun j : Plane B => fun _ => (ih B hB j).const_mul (T j))
    filter_upwards [hp,Metric.tendsto_nhds.mp hl _ (half_pos heps)] with k hk hsize
    have hw (S : Rect) :
        ‖window L (N k) (pinned i (N k) (error (N k) (X k i) c) (X k))
          (fun b => indicator (S.tests r b))‖ < ε/8 * scale (N k) := by
      rw [← hx k]
      exact hk _ (X k) (S.tests_chain r)
    have hh := (R k).gap_error hd r (he k) (hy k) c hw
    rw [dist_zero_right] at hsize ⊢
    refine (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add hh hsize).trans_eq ?_)
    ring

theorem factorize (hs : Structure) (hL : Separate L) (ho : Oblique L)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (χ : ι → Eight → Phase)
    (hu : ∀ i, Regular (planeData P N hn ht (fun k => χ k i))) (R : ι → Rect) :
    Tendsto (fun k =>
      ((∑ z ∈ (R k).cut L (N k), phaseProduct L (χ k) z) -
        (R k).share L (N k) * (∑ z ∈ sample L (N k), phaseProduct L (χ k) z)) /
        (scale (N k):ℂ)) P (𝓝 0) := by
  have h := remove_all hs hL ho hn ht χ hu R univ 1 one_pos 0
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have he : restrictPhases χ univ k = χ k := by funext j; simp [restrictPhases]
  have hh (S : Rect) : S.part L (N k) (0:Plane 1) = S.cut L (N k) :=
    filter_true_of_mem fun _ _ => Subsingleton.elim _ _
  rw [he,Rect.gap,Rect.trial,Rect.trial,hh,hh,Rect.full]

end Pythagorean.Drift

