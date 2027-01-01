import Pythagorean.DriftRay

/-!
# Linear independence after the logarithmic term has been removed
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Infinitesimal Filter Set
open scoped Topology

variable {p q : ℕ} {t : Turn p} {u : Turn q}

theorem right_derivatives {f g : ℝ → ℝ} {a b c : ℝ}
    (hf : HasDerivAt f b a) (hg : HasDerivAt g c a) (he : f =ᶠ[𝓝[>] a] g) :
    f a = g a ∧ b = c := by
  have h₀ : f a = g a :=
    tendsto_nhds_unique (hf.continuousAt.continuousWithinAt.congr' he)
      hg.continuousAt.continuousWithinAt
  have h₁ : HasDerivWithinAt f c (Ioi a) a :=
    hg.hasDerivWithinAt.congr_of_eventuallyEq he h₀
  exact ⟨h₀,(hf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi a)).symm.trans
    (h₁.derivWithin (uniqueDiffWithinAt_Ioi a))⟩

theorem row_derivative {r : ℝ} (hx : 0 < X t r) (a b : ℝ) :
    HasDerivAt (fun x => evalRow (rate t x) a b) (velocity t r * (a-b)) r :=
  ((rate_derivative t hx).mul_const (a-b)).const_add b

theorem rigid_rows {a b c d : ℝ} (hu : lower t ∈ Ioo (lower u) (upper u))
    (ht : lower t < upper t)
    (he : ∀ᶠ r in 𝓝[>] (lower t), evalRow (rate t r) a b = evalRow (rate u r) c d) :
    rowSize a b c d = 0 := by
  obtain ⟨hy,hx⟩ := (inside_iff u _).mp hu
  obtain ⟨h₀,h₁⟩ := right_derivatives (row_derivative (X_lower t) a b)
    (row_derivative (hy.trans hx) c d) he
  have hv := (rate_strict u hu).2
  rw [velocity_lower,zero_mul] at h₁
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_left hv.ne')
  subst c
  simp only [evalRow,rate_lower,sub_self,mul_zero,zero_mul,add_zero] at h₀
  subst b
  obtain ⟨r,hr,hr',hr''⟩ := (he.and
    ((show ∀ᶠ r in 𝓝[>] (lower t), lower t < r from self_mem_nhdsWithin).and
      ((show ∀ᶠ r in 𝓝 (lower t), r < upper t from Iio_mem_nhds ht).filter_mono nhdsWithin_le_nhds))).exists
  have hp := (rate_strict t (show r ∈ Ioo _ _ from ⟨hr',hr''⟩)).1
  simp only [evalRow,sub_self,mul_zero,add_zero,add_eq_left] at hr
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hp.ne')
  simp [ha,rowSize]

end Pythagorean.Drift

