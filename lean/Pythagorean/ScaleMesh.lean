import Pythagorean.ScaleBessel
import Pythagorean.ScaleDistance

/-!
# Approximate translation by one short step on a compact scale interval
-/

noncomputable section

namespace Pythagorean.PrimeScale.Data

open Real Set Concentration

variable {ι G : Type} [CommGroup G] (d : Data ι G)

theorem sparse_mesh (u w : ℝ) {τ : ℝ} (ht : 0 < τ) :
    ∃ B : Set ℕ, Sparse B ∧ ∀ p ∉ B, ∀ t ∈ Icc u w, ∀ v, |d.deviation t p v| ≤ τ := by
  classical
  obtain ⟨s,_,hs,he⟩ := finite_cover_balls_of_compact
    (show IsCompact (Icc u w) from isCompact_Icc) (show 0 < τ/4 by positivity)
  let B := ⋃ t ∈ hs.toFinset, d.bad t (τ/2)
  refine ⟨B,Sparse.biUnion fun t _ => d.sparse_deviation t (half_pos ht),?_⟩
  intro p hp t ht' v
  obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (he ht')
  have h₁ : |d.deviation x p v| < τ/2 := by
    by_contra! hh
    exact hp (mem_iUnion₂.mpr ⟨x,hs.mem_toFinset.mpr hx,v,hh⟩)
  have h₂ : |t-x| < τ/4 := by rw [← Real.dist_eq]; exact hx'
  have h₃ := d.distance (t-log p) (x-log p) (v/d.value p)
  rw [sub_sub_sub_cancel_right] at h₃
  have h₄ := d.distance t x v
  unfold deviation at h₁ ⊢
  have ha := abs_le.mp h₃
  have hb := abs_le.mp h₄
  have hc := abs_lt.mp h₁
  rw [abs_le]
  constructor <;> linarith

theorem translate (u w : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → ∃ a : ℝ, δ ≤ a ∧ a ≤ ε ∧
      ∃ r : ι → G, ∀ t ∈ Icc u w, ∀ v, |d.atom (t+a) v - d.atom t (v*r)| ≤ τ := by
  obtain ⟨δ,hδ,h⟩ := prime_gap he
  refine ⟨δ,hδ,fun τ ht => ?_⟩
  obtain ⟨B,hB,hb⟩ := d.sparse_mesh u (w+ε) (half_pos ht)
  obtain ⟨p,q,_,_,hp,hq,ha,ha'⟩ := h B hB
  let a := log (q:ℝ) - log p
  refine ⟨a,ha,ha',d.value p / d.value q,?_⟩
  intro t ht' v
  have hv : t+a ∈ Icc u (w+ε) :=
    ⟨ht'.1.trans (le_add_of_nonneg_right (hδ.le.trans ha)),add_le_add ht'.2 ha'⟩
  have hu : t ∈ Icc u (w+ε) := ⟨ht'.1,ht'.2.trans (le_add_of_nonneg_right he.le)⟩
  have h₁ := hb q hq _ hv v
  have h₂ := hb p hp _ hu (v*(d.value p / d.value q))
  unfold deviation at h₁ h₂
  rw [show t+a-log q = t-log p by unfold a; ring] at h₁
  rw [← mul_div_assoc,div_right_comm,mul_div_cancel_right] at h₂
  rw [abs_sub_comm] at h₁
  rw [← mul_div_assoc]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

end Pythagorean.PrimeScale.Data

