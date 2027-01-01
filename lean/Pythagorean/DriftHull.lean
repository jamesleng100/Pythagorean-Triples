import Pythagorean.DriftAngles
import Pythagorean.DriftTable
import Pythagorean.DriftLifts

/-!
# The annulus bounds the set of real lifts after correcting drift
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Bands Deviations Finset

variable {p q N k : ℕ} {t : Turn p} {u : Turn q} {τ K B : ℝ} {z : Lattice}
  {U : D → ℝ} {C : Four → ℝ}

def radius (k : ℕ) (B K : ℝ) := K + k * (4*B) + 4*B

def crate (k : ℕ) (B K : ℝ) : Set (Slots k → ℝ) :=
  Set.Icc (fun _ => -radius k B K) (fun _ => radius k B K)

theorem original_mem (s : Split U k B) (x : Eight → D)
    (hb : 0 ≤ B) (hk : 0 ≤ K) (hw : width (entry U C x) ≤ K) :
    (fun i : Slots k => original s C x i.1 i.2) ∈ crate k B K := by
  have h (j : Four) (i : Index k) : |original s C x j i| ≤ radius k B K := by
    cases i with
    | some i => exact (original_small s C x j i).trans (le_add_of_nonneg_left (by positivity))
    | none =>
      let f := fun i : Fin k => s.coef i * original s C x j (some i)
      have hh : |∑ i, f i| ≤ (k:ℝ)*(4*B) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have h₁ (i : Fin k) : |f i| ≤ 4*B := by
          unfold f
          rw [abs_mul,abs_of_nonneg (s.coef_mem i).1]
          exact (mul_le_of_le_one_left (abs_nonneg _) (s.coef_mem i).2).trans
            (original_small s C x j i)
        simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
          sum_le_sum (s := univ) (fun i _ => h₁ i)
      have he : original s C x j none = delta (entry U C x) j - ∑ i, f i :=
        eq_sub_of_add_eq (original_eq s C x j)
      rw [he]
      exact (abs_sub _ _).trans ((add_le_add ((delta_bound _ _).trans hw) hh).trans
        (le_add_of_nonneg_right (by positivity)))
  exact ⟨fun i => (abs_le.mp (h i.1 i.2)).1,fun i => (abs_le.mp (h i.1 i.2)).2⟩

def adjust (t : Turn p) (u : Turn q) (γ : Index k → ℝ)
    (v : (Slots k → ℝ) × ℝ) (i : Slots k) :=
  v.1 i - γ i.2 * delta (angle t u v.2) i.1

def hull (t : Turn p) (u : Turn q) (γ : Index k → ℝ) (B K τ : ℝ) :=
  adjust t u γ '' (crate k B K ×ˢ window t u τ)

theorem hull_compact (t : Turn p) (u : Turn q) (γ : Index k → ℝ)
    (B K : ℝ) (hτ : 0 < τ) : IsCompact (hull t u γ B K τ) := by
  have hc : IsCompact (crate k B K) := isCompact_Icc
  apply (hc.prod (compact_window t u hτ)).image_of_continuousOn
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro i
  have ha (j) := (angle_continuous hτ hx.2 j).comp
    (show ContinuousAt Prod.snd x from continuousAt_snd)
  exact ((continuous_apply i).continuousAt.comp continuousAt_fst).sub
    (continuousAt_const.mul ((ha i.1).sub (ha base)))

def lift (s : Split U k B) (C : Four → ℝ) (γ : Index k → ℝ) (x : Eight → D)
    (i : Slots k) := corrected s C γ x i.1 i.2

theorem lift_mem (s : Split U k B) (γ : Index k → ℝ) (hb : 0 ≤ B)
    (hτ : 0 < τ) (hk : 0 ≤ K) (hz : z ∈ sample (forms t u) N)
    (he : Event t u U C τ K N z) :
    lift s C γ (inputs (forms t u) z) ∈ hull t u γ B K τ := by
  refine ⟨(_,ray z),⟨original_mem s _ hb hk he.2.2.1,sample_ray hz hτ he.1⟩,?_⟩
  funext i
  simp only [adjust,lift,corrected,logs_eq hz]
  rfl

end Pythagorean.Drift

