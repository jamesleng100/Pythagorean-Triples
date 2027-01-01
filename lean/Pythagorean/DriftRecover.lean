import Pythagorean.DriftHull
import Pythagorean.DriftZeros

/-!
# Recovering the off-diagonal equation from a real lift and a ray
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Deviations Bands Infinitesimal

variable {p q N k : ℕ} {t : Turn p} {u : Turn q} {τ K B : ℝ} {z : Lattice}
  {U : D → ℝ} {C : Four → ℝ}

abbrev Coefs (k : ℕ) := Fin k → ℝ
abbrev Values (k : ℕ) := Slots k → ℝ

def combine (b : Coefs k) (V : Values k) (j : Four) :=
  linear b (fun i => V (j,i))

def readout (t : Turn p) (u : Turn q) (γ : Index k → ℝ) (b : Coefs k) (V : Values k)
    (r : ℝ) (j : Four) :=
  combine b V j + linear b γ * angle t u r j

def discrepancy (t : Turn p) (u : Turn q) (γ : Index k → ℝ) (b : Coefs k) (V : Values k)
    (r : ℝ) :=
  contrast (rate t r) (rate u r) (readout t u γ b V r)

theorem readout_exact (s : Split U k B) (C : Four → ℝ) (γ : Index k → ℝ)
    (hz : z ∈ sample (forms t u) N) :
    delta (readout t u γ s.coef (lift s C γ (inputs (forms t u) z)) (ray z)) =
      delta (entry U C (inputs (forms t u) z)) := by
  let x := inputs (forms t u) z
  have he (j) : combine s.coef (lift s C γ x) j + linear s.coef γ *
      delta (angle t u (ray z)) j = delta (entry U C x) j := by
    rw [← logs_eq hz]
    exact restore s C γ x j
  funext j
  have hj := he j
  have hb := he base
  unfold delta at hj hb
  change delta (readout t u γ s.coef (lift s C γ x) (ray z)) j = _
  simp only [delta,readout]
  unfold x at *
  linarith only [hj,hb]

theorem readout_event (s : Split U k B) (γ : Index k → ℝ)
    (hz : z ∈ sample (forms t u) N) (he : Event t u U C τ K N z) :
    let V := lift s C γ (inputs (forms t u) z)
    1 ≤ width (readout t u γ s.coef V (ray z)) ∧
      |discrepancy t u γ s.coef V (ray z)| ≤ 2 * tolerance N * K := by
  have hx := readout_exact s C γ hz
  dsimp only
  rw [discrepancy,← delta_width,hx,delta_width,← delta_contrast,hx,delta_contrast,
    rate_eq _ (axis_pos hz),rate_eq _ (axis_pos hz)]
  exact ⟨he.2.1,he.2.2.2⟩

theorem readout_zero (t : Turn p) (u : Turn q) (γ : Index k → ℝ) (b : Coefs k)
    (V : Values k) (r : ℝ) :
    discrepancy t u γ b V r = 0 ↔
      angular t (linear b γ) (combine b V (false,false)) (combine b V (false,true)) r =
      angular u (linear b γ) (combine b V (true,false)) (combine b V (true,true)) r := by
  rw [discrepancy,contrast,sub_eq_zero]
  rfl

theorem finite_exceptions (hne : p ≠ q) (hτ : 0 < τ) (γ : Index k → ℝ)
    (b : Coefs k) (V : Values k) :
    {r | r ∈ window t u τ ∧ 1 ≤ width (readout t u γ b V r) ∧
      discrepancy t u γ b V r = 0}.Finite := by
  by_cases h : linear b γ = 0 ∧ width (combine b V) = 0
  · have he (r) : readout t u γ b V r = combine b V := by
      funext j
      rw [readout,h.1,zero_mul,add_zero]
    apply (Set.finite_empty (α := ℝ)).subset
    intro r hr
    have hh := hr.2.1
    rw [he,h.2] at hh
    exact (not_le.mpr one_pos hh).elim
  have hh := finite_rays (t := t) (u := u) (β := linear b γ)
    (a := combine b V (false,false)) (b := combine b V (false,true))
    (c := combine b V (true,false)) (d := combine b V (true,true))
    hne (compact_window t u hτ) (window_inside hτ) h
  exact hh.subset fun r hr => ⟨hr.1,(readout_zero _ _ _ _ _ _).mp hr.2.2⟩

end Pythagorean.Drift
