import Pythagorean.LocalCellError
import Pythagorean.LocalFit

/-!
# From a uniform scalar bound and an arithmetic approximation to an experiment
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Concentration Pythagorean.Cube
open scoped Classical

variable {Q N : ℕ} {L : Eight → Lattice} {E : Finset ℕ} {ε ρ δ τ : ℝ}
    {G : Type} [CommGroup G] {r : Plane Q} {T : ℕ → G} {S : ZMod Q → G} {U : D →* G}

theorem keep_near (he : ∀ n : ℕ, 0 < n → n ≤ 2*N → n ∉ E → U (posNat n) = S n * T n)
    (hc : ∀ ψ, ‖diffLaw L r N T ψ‖ ≤ ε + ρ/2 * mass L r N)
    (hk : (keep L E r N ε ρ).Nonempty) :
    ScalarNear (fun z : keep L E r N ε ρ => valuesAt L U z.val / shifts L S r)
      (fun n : Interval N => T n.val) ρ := by
  apply close_of_count hk (fun z => valuesAt L U z / shifts L S r) T N
  intro ψ
  have hh : good L E r N ε ρ := by
    by_contra hn
    simp [keep,hn] at hk
  rw [keep,if_pos hh]
  have ht := variation (L := L) he r ψ
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ z ∈ points L r N, phase ψ (evaluate L T z)) _).trans
    ((add_le_add ht (law_count ψ (hc ψ))).trans ?_)
  unfold good at hh
  linarith only [hh]

variable [NeZero Q]

theorem build_experiment (hL : Separate L) (hd : 0 < δ) (hr : 0 < ρ)
    (he : 0 ≤ ε) (hc : (count Q:ℝ)*ε ≤ δ*ρ/32)
    (ht : 0 ≤ τ) (ht' : 8 * (Fintype.card Eight:ℝ) * τ ≤ δ*ρ/32)
    (hf : Fit N U S T τ)
    (hm : ∀ r : Plane Q, mass L r N ≤ (4+δ/8) / count Q)
    (hl : ∀ r : Plane Q, ∀ ψ, ‖diffLaw L r N T ψ‖ ≤ ε + ρ/2 * mass L r N) :
    ∃ X : Experiment L N (count Q) δ ρ U,
      X.residual = (fun n => T n.val) ∧ X.shift = fun i => shifts L S (index Q i) := by
  obtain ⟨E,hE,hg⟩ := hf
  have hb : 2 * (∑ z ∈ sample L N, flag (bad L E z)) ≤ δ*ρ/32 * scale N := by
    refine (mul_le_mul_of_nonneg_left (bad_bound hL ht hE) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right ht' (scale_pos N).le)
  let X : Experiment L N (count Q) δ ρ U :=
    { windows := to_windows hd hr he hc hb hm
      residual := fun n => T n.val
      shift := fun i => shifts L S (index Q i)
      scalar := fun i hi => keep_near hg (hl (index Q i)) hi }
  exact ⟨X,rfl,rfl⟩

end Pythagorean.Residues

