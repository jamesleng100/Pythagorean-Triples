import Pythagorean.CubeBound
import Pythagorean.CubeSmooth
import Pythagorean.Action

/-!
# Analytic hypothesis in the form needed from Frantzikinakis–Host

This is an explicit hypothesis. The structured function is a
convolution with a bounded kernel that changes slowly under one step Q.
The remainder is estimated by a Gowers moment on the ambient prime group.
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Filter

def phaseAt (χ : D →* Circle) (n : ℕ) : ℂ := χ (posNat n)

def pad (N M : ℕ) (χ : D →* Circle) (x : ZMod M) : ℂ :=
  if x.val ∈ Finset.Icc 1 N then phaseAt χ x.val else 0

def Structure : Prop :=
  ∀ B d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε →
    ∃ (Q : ℕ) (R : ℝ), 0 < Q ∧ 0 < R ∧
      ∀ᶠ N : ℕ in atTop, ∀ (M : ℕ) [Fact M.Prime], N < M → M ≤ B*N →
        ∃ K : ZMod M → ℂ, Kernel Q R K ∧ ∀ χ : D →* Circle,
          moment d (pad N M χ - smooth N K (phaseAt χ)) ≤ ε^(2^(d+1))

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {L : X →+ Y} {w : Y →+ X} {d : ℕ} {g : X → ℂ} {δ ε R : ℝ}

theorem Factors.bounded (h : Factors L d g) (x : X) : ‖g x‖ ≤ 1 := by
  induction h with
  | unit => simp
  | cons ha _ ih =>
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_one₀ (ha.1 x) (norm_nonneg _) ih

theorem mean_compare [Fintype X] [Fintype Y] (hw : ∀ t, L (w t) = t)
    (hg : Factors L d g) {f s : Y → ℂ}
    (he : 0 < ε) (h : moment d (f-s) ≤ ε^(2^(d+1))) (hs : ∀ y, ‖s y‖ ≤ δ) :
    ‖cmean (fun x => f (L x)*g x)‖ ≤ ε + δ := by
  have hu : ‖cmean (fun x => (f-s) (L x) * g x)‖ ≤ ε := by
    by_contra! ht
    exact ((von_neumann hw hg (f-s)).trans h).not_gt
      (pow_lt_pow_left₀ ht he.le (by positivity))
  have hv : ‖cmean (fun x => s (L x)*g x)‖ ≤ δ :=
    mean_bound fun x => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg.bounded x)).trans (hs _)
  have hh : (fun x => (f-s) (L x) * g x) =
      fun x => f (L x)*g x - s (L x)*g x := by funext x; rw [Pi.sub_apply,sub_mul]
  rw [hh,mean_sub] at hu
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hu hv)

theorem kernel_choices (Q : ℕ) (hr : 0 < R) (hd : 0 < δ) :
    ∃ (b : ℕ) (α : ℝ), 0 < b ∧ 0 < α ∧
      δ/4 + (Fintype.card (Cells Q b)*R*α + R/b) < δ := by
  obtain ⟨b,hb⟩ := exists_nat_gt (R/(δ/4))
  have hp : (0:ℝ) < b := lt_trans (by positivity) hb
  let C := Fintype.card (Cells Q b) * R
  have hc : 0 ≤ C := by unfold C; positivity
  let α := (δ/4)/(C+1)
  have ha : 0 < α := by unfold α; positivity
  refine ⟨b,α,by exact_mod_cast hp,ha,?_⟩
  have h₁ : α*(C+1) = δ/4 := div_mul_cancel₀ _ (by positivity)
  have h₂ : R/(b:ℝ) < δ/4 :=
    (div_lt_iff₀ hp).mpr (by linarith only [(div_lt_iff₀ (by positivity : 0 < δ/4)).mp hb])
  change δ/4 + (C*α + R/b) < δ
  linarith only [hd,ha,h₁,h₂]

end Pythagorean.Cube

