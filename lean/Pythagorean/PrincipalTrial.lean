import Pythagorean.PrincipalProfile

/-!
# Conditioning on a finite list of uniform local samples

A column corresponds to fixing all independent interval draws. At least
one column has a positive proportion of successful local samples.
-/

noncomputable section

namespace Pythagorean.Principal

open Set Gaussian Concentration
open scoped Classical

variable {I X G W : Type} [Fintype I] [Fintype X] [Fintype W]

theorem average_product (p : W → I → X → G) (A : Set (I → G)) :
    avg (fun r => product (p r) A) =
    avg (fun x : I → X => empirical (@id W) {r | draws (p r) x ∈ A}) := by
  change avg (fun r => avg fun x => flag (draws (p r) x ∈ A)) =
    avg (fun x => avg fun r => flag (draws (p r) x ∈ A))
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

theorem product_bound [Nonempty X] (p : W → I → X → G) (A : Set (I → G)) {c : ℝ}
    (h : ∀ x : I → X, empirical (@id W) {r | draws (p r) x ∈ A} ≤ c) :
    avg (fun r => product (p r) A) ≤ c := by
  rw [average_product]
  exact avg_le h

structure Trial (L : Eight → Lattice) (N : ℕ) (T : Scheme) (k C : ℕ)
    (δ ρ : ℝ) where
  pos : 0 < C
  residual : Interval N → T.LabelsAt k
  shift : Fin C → Eight → T.LabelsAt k
  joint : Fin C → Mass (Eight → T.LabelsAt k)
  near : ∀ r, Near (joint r) (product (fun i n => shift r i * residual n)) ρ
  mixture : ∀ A : Set (Eight → T.LabelsAt k), portion L N (T.labels k ⁻¹' A) ≤
    4 * avg (fun r => joint r A) + δ/4

namespace Trial

variable {L : Eight → Lattice} {N k B C : ℕ} {T : Scheme} {δ η ρ κ : ℝ}
    (P : Trial L N T k C δ ρ)

def toProfile (hr : ρ ≤ κ)
    (h : FewRatios (fun n => T.project k (posNat n.val)) P.residual B (η/2)) :
    Profile L N T k B C δ η κ where
  residual := P.residual
  shift := P.shift
  joint := P.joint
  few := h
  near r := (P.near r).weaken hr
  combine A u _ hu := by
    haveI : Nonempty (Fin C) := ⟨⟨0,P.pos⟩⟩
    exact (P.mixture A).trans (add_le_add (mul_le_mul_of_nonneg_left
      (avg_le hu) (by norm_num)) le_rfl)

def entry (r : Fin C) (i : Eight) (n : Interval N) := P.shift r i * P.residual n

def column (y : Eight → T.LabelsAt k) :=
  {r | P.shift r * y ∈ (T.descend k).pass k}

theorem positive_column (hn : 0 < N) (hd : 0 < δ) (hs : δ ≤ portion L N (T.pass k))
    (hc : ∀ (μ ν : Mass (Eight → T.LabelsAt k)), Independent ν → Near μ ν ρ →
      |μ ((T.descend k).pass k) - ν ((T.descend k).pass k)| ≤ δ/32) :
    ∃ y, δ/8 < empirical (@id (Fin C)) (P.column y) := by
  letI := interval_has hn
  haveI : Nonempty (Fin C) := ⟨⟨0,P.pos⟩⟩
  let A := (T.descend k).pass k
  have h₁ : δ ≤ 4 * avg (fun r => P.joint r A) + δ/4 := by
    have he : T.labels k ⁻¹' A = T.pass k := Set.ext (T.descend_pass k)
    exact hs.trans (he ▸ P.mixture A)
  have h₂ : avg (fun r => P.joint r A) ≤ avg (fun r => product (P.entry r) A + δ/32) := by
    refine avg_mono fun r => ?_
    exact sub_le_iff_le_add'.mp (abs_le.mp
      (hc _ (product (P.entry r)) (product_independent _) (P.near r))).2
  rw [avg_add,avg_const] at h₂
  by_contra! h
  have h₃ : avg (fun r => product (P.entry r) A) ≤ δ/8 :=
    product_bound _ _ fun x => h (fun i => P.residual (x i))
  linarith only [hd,h₁,h₂,h₃]

end Trial

end Pythagorean.Principal

