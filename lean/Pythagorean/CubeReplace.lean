import Pythagorean.CubeResidualDetect
import Pythagorean.SignalChunks

/-!
# Replacement of one designated phase by its common residue mean

There is no restriction on the other bounded factors except that
their linear forms are fixed and transverse to the designated one.
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Finset Gaussian Sieve
open scoped Topology

variable {ι I : Type} {a : Lattice} {s : Finset I} {v : I → Lattice}
    {d : PrimeScale.Data ι Circle} {c : ℂ} {N : ι → ℕ}

theorem corr_bound (a : Lattice) (s : Finset I) (v : I → Lattice) (N : ℕ)
    (χ : D →* Circle) {f : I → ℤ → ℂ} (hf : ∀ i ∈ s, ∀ t, ‖f i t‖ ≤ 1) :
    ‖corr a s v N χ f‖ ≤ 4 * scale N := by
  rw [corr]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_)
  · intro z _
    rw [norm_mul,norm_prod]
    exact mul_le_one₀ (clip_bound _ _ _) (prod_nonneg fun _ _ => norm_nonneg _)
      (prod_le_one (fun _ _ => norm_nonneg _) (fun i hi => hf i hi _))
  rw [sum_const,nsmul_eq_mul,box_card,scale]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

theorem Structure.replace (h : Structure) (hN : Tendsto N d.P atTop)
    (hd : ∀ i, d.N i = (↑(2*N i:ℕ) : ℝ)) (hu : Signal.Flat d c)
    (ha : a ≠ 0) (ht : ∀ j ∈ s, det a (v j) ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (d.P : Filter ι), ∀ f : I → ℤ → ℂ, (∀ j ∈ s, ∀ t, ‖f j t‖ ≤ 1) →
      ‖corr a s v (N i) (d.η i) f - c * corr a s v (N i) 1 f‖ < ε * scale (N i) := by
  obtain ⟨u⟩ := factor_axis ha
  obtain ⟨Q,b,α,_,_,hα,hh⟩ := h.residual_detect u s v ht (half_pos he)
  have ha' : Tendsto (fun i => (d.η i (posNat u.d):ℂ) * c) d.P (𝓝 c) := by
    rcases hu.axis with rfl|h'
    · simp
    simpa only [phaseAt,one_mul] using (h' u.d u.pos).mul_const c
  filter_upwards [hN.eventually hh,hu.chunks Q b hα,Metric.tendsto_nhds.mp ha'
    (ε/8) (by positivity)] with i hi hc hε
  intro f hf
  have hl : ‖u.residual s v (N i) (d.η i) c f‖ < ε/2 * scale (N i) := by
    by_contra! hn
    obtain ⟨r,hr⟩ := hi _ _ f hu.small hf hn
    rw [hd,Nat.floor_natCast] at hc
    exact hr.not_gt (hc _ (u.extent_bounds _).2 r)
  rw [dist_eq_norm] at hε
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((d.η i (posNat u.d):ℂ)*c * corr a s v (N i) 1 f) _).trans_lt ?_
  rw [← sub_mul,norm_mul]
  refine (add_lt_add_of_lt_of_le hl (mul_le_mul hε.le (corr_bound a s v (N i) 1 hf)
    (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

end Pythagorean.Cube

