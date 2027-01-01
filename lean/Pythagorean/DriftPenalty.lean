import Pythagorean.DriftRecover

/-!
# Compactness of the normalized equation away from its exceptional rays
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Bands Infinitesimal Set

abbrev Assignment (k : ℕ) := Coefs k × Values k × ℝ

variable {p q k : ℕ} {t : Turn p} {u : Turn q} {τ : ℝ} {v : Assignment k}

def penalty (t : Turn p) (u : Turn q) (γ : Index k → ℝ)
    (b : Coefs k) (x : UnitAddTorus (Slots k)) (v : Assignment k) :=
  max (max (dist v.1 b) (dist (reduction v.2.1) x))
    (max (1-width (readout t u γ v.1 v.2.1 v.2.2)) |discrepancy t u γ v.1 v.2.1 v.2.2|)

theorem penalty_continuous (γ : Index k → ℝ) (b : Coefs k) (x : UnitAddTorus (Slots k))
    (hτ : 0 < τ) (hv : v.2.2 ∈ window t u τ) :
    ContinuousAt (penalty t u γ b x) v := by
  obtain ⟨h₁,h₂⟩ := window_inside hτ _ hv
  have h₃ : ContinuousAt (fun y : Assignment k => rate t y.2.2) v :=
    (rate_continuous t h₁).comp continuousAt_snd |>.comp continuousAt_snd
  have h₄ : ContinuousAt (fun y : Assignment k => rate u y.2.2) v :=
    (rate_continuous u h₂).comp continuousAt_snd |>.comp continuousAt_snd
  have hr (j) : ContinuousAt (fun y : Assignment k =>
      readout t u γ y.1 y.2.1 y.2.2 j) v := by
    have ha : ContinuousAt (fun y : Assignment k => angle t u y.2.2 j) v :=
      (angle_continuous hτ hv j).comp continuousAt_snd |>.comp continuousAt_snd
    unfold readout combine linear
    fun_prop
  have hd : ContinuousAt (fun y : Assignment k => reduction y.2.1) v :=
    reduction_continuous.continuousAt.comp (by fun_prop)
  unfold penalty width rowSize discrepancy contrast evalRow
  fun_prop

theorem penalty_le (γ : Index k → ℝ) (b : Coefs k) (x : UnitAddTorus (Slots k)) :
    penalty t u γ b x v ≤ 0 ↔ v.1 = b ∧ reduction v.2.1 = x ∧
      1 ≤ width (readout t u γ v.1 v.2.1 v.2.2) ∧ discrepancy t u γ v.1 v.2.1 v.2.2 = 0 := by
  simp only [penalty,max_le_iff,dist_le_zero,sub_nonpos,abs_nonpos_iff,and_assoc]

theorem compact_lower {E : Type} [TopologicalSpace E] {D : Set E} (hc : IsCompact D)
    {f : E → ℝ} (h : ∀ x ∈ D, ContinuousAt f x) (hp : ∀ x ∈ D, 0 < f x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ D, ε ≤ f x := by
  rcases D.eq_empty_or_nonempty with he|he
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn he (fun y hy => (h y hy).continuousWithinAt)
  exact ⟨f x,hp x hx,fun y hy => hmin hy⟩

end Pythagorean.Drift
