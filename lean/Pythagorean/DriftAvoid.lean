import Pythagorean.DriftPenalty
import Pythagorean.DriftPanels

/-!
# Trapping all near coincidences above a neighbourhood of one torus point
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Principal Bands Infinitesimal Deviations Set

variable {p q k : ℕ} {τ δ B K : ℝ}

theorem avoid_outside (t : Turn p) (u : Turn q) (hne : p ≠ q) (hτ : 0 < τ)
    (hδ : 0 < δ) (γ : Index k → ℝ) (b : Coefs k) (x : UnitAddTorus (Slots k))
    (B K : ℝ) :
    ∃ (O : Set ℝ) (ε : ℝ), Cover (forms t u) δ O ∧ 0 < ε ∧
      ∀ v : Assignment k, v.1 ∈ Icc 0 1 → v.2.1 ∈ hull t u γ B K τ →
        v.2.2 ∈ window t u τ → penalty t u γ b x v < ε → v.2.2 ∈ O := by
  let H := hull t u γ B K τ
  have hh : IsCompact H := hull_compact t u γ B K hτ
  let E := fun V => {r | r ∈ window t u τ ∧ 1 ≤ width (readout t u γ b V r) ∧
    discrepancy t u γ b V r = 0}
  have hf : (⋃ V ∈ {V | V ∈ H ∧ reduction V = x}, E V).Finite :=
    (finite_lifts hh x).biUnion (fun V _ => finite_exceptions hne hτ γ b V)
  obtain ⟨O,ho,hs,hc⟩ := Cover.finite_open (forms t u) hf hδ
  let D : Set (Assignment k) := Icc 0 1 ×ˢ H ×ˢ (window t u τ ∩ Oᶜ)
  have hd : IsCompact D := isCompact_Icc.prod
    (hh.prod ((compact_window t u hτ).inter_right ho.isClosed_compl))
  have hp (v : Assignment k) (hv : v ∈ D) : 0 < penalty t u γ b x v := by
    by_contra! he
    obtain ⟨he,hx,hw,hr⟩ := (penalty_le γ b x).mp he
    rw [he] at hw hr
    exact hv.2.2.2 (hs (mem_iUnion₂.mpr ⟨v.2.1,⟨hv.2.1,hx⟩,hv.2.2.1,hw,hr⟩))
  obtain ⟨ε,he,h⟩ := compact_lower hd
    (fun v hv => penalty_continuous γ b x hτ hv.2.2.1) hp
  refine ⟨O,ε,hc,he,fun v hb hv hw hl => ?_⟩
  by_contra hr
  exact hl.not_ge (h v ⟨hb,hv,hw,hr⟩)

theorem trap (t : Turn p) (u : Turn q) (hne : p ≠ q) (hτ : 0 < τ)
    (hδ : 0 < δ) (γ : Index k → ℝ) (b : Coefs k) (x : UnitAddTorus (Slots k))
    (hb : 0 ≤ B) (hk : 0 ≤ K) :
    ∃ (O : Set ℝ) (ε : ℝ), Cover (forms t u) δ O ∧ 0 < ε ∧
      ∀ (N : ℕ) (U : D → ℝ) (s : Split U k B) (C : Four → ℝ),
        dist s.coef b < ε → 2*tolerance N*K < ε →
        ∀ z ∈ sample (forms t u) N, Event t u U C τ K N z →
          dist (table (forms t u) s C γ z) x < ε → ray z ∈ O := by
  obtain ⟨O,ε,hc,he,h⟩ := avoid_outside t u hne hτ hδ γ b x B K
  refine ⟨O,ε,hc,he,?_⟩
  intro N U s C hd ht z hz hev hx
  let V := lift s C γ (inputs (forms t u) z)
  obtain ⟨hw,hr⟩ := readout_event s γ hz hev
  exact h (s.coef,V,ray z) ⟨fun i => (s.coef_mem i).1,fun i => (s.coef_mem i).2⟩
    (lift_mem s γ hb hτ hk hz hev) (sample_ray hz hτ hev.1)
    (max_lt (max_lt hd hx) (max_lt ((sub_nonpos.mpr hw).trans_lt he) (hr.trans_lt ht)))

end Pythagorean.Drift
