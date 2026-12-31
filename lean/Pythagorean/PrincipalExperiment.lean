import Pythagorean.PrincipalTensor
import Pythagorean.PrincipalTrial
import Pythagorean.PrincipalMixture

/-!
# A finite scalar formulation of the local profile problem
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian
open scoped Classical

variable {L : Eight → Lattice} {N C : ℕ} {δ ρ : ℝ} {G : Type} [CommGroup G]
    {U : D →* G}

def valuesAt (L : Eight → Lattice) (U : D →* G) (z : Lattice) := U ∘ inputs L z

structure Experiment (L : Eight → Lattice) (N C : ℕ) (δ ρ : ℝ) (U : D →* G) where
  windows : Windows L N C δ
  residual : Interval N → G
  shift : Fin C → Eight → G
  scalar : ∀ r, (windows.points r).Nonempty →
    ScalarNear (fun z : windows.points r => valuesAt L U z.val / shift r) residual ρ

namespace Experiment

variable (E : Experiment L N C δ ρ U)

def joint (r : Fin C) :=
  if (E.windows.points r).Nonempty then
    empirical (fun z : E.windows.points r => valuesAt L U z.val)
  else product (fun i n => E.shift r i * E.residual n)

theorem compare (hρ : 0 ≤ ρ) (r : Fin C) :
    Near (E.joint r) (product (fun i n => E.shift r i * E.residual n)) ρ := by
  by_cases h : (E.windows.points r).Nonempty
  · rw [joint,if_pos h]
    have ht := scalar_near hρ (E.scalar r h) (E.shift r)
    have he (a b : Eight → G) : b * (a/b) = a := by rw [mul_comm,div_mul_cancel]
    simpa only [he] using ht
  rw [joint,if_neg h]
  exact Near.self _ hρ

theorem covers (A : Set (Eight → G)) (r : Fin C) :
    rate (E.windows.points r) (fun z => valuesAt L U z ∈ A) ≤ E.joint r A := by
  by_cases h : (E.windows.points r).Nonempty
  · rw [joint,if_pos h]
    exact le_rfl
  have he : rate (E.windows.points r) (fun z => valuesAt L U z ∈ A) = 0 := by
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [rate,Concentration.avg]
  rw [he]
  exact (E.joint r).nonneg _

end Experiment

def Trial.ofExperiment {T : Scheme} {k : ℕ} (hd : 0 < δ) (hr : 0 ≤ ρ)
    (E : Experiment L N C δ ρ (T.project k)) : Trial L N T k C δ ρ where
  pos := E.windows.pos
  residual := E.residual
  shift := E.shift
  joint := E.joint
  near := E.compare hr
  mixture A := E.windows.mixture hd T k A _ (E.covers A)

end Pythagorean.Principal

