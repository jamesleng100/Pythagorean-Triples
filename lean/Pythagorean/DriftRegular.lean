import Pythagorean.DriftClass

/-!
# Uniform prefix estimates in each residue class

The constant can depend on the class. It is independent of the
endpoints of the interval.
-/

noncomputable section

namespace Pythagorean.Drift

open Filter Finset Signal Cube
open scoped Topology

variable {ι : Type} {d : PrimeScale.Data ι Circle} {χ : Phase} {Q : ℕ}

def Regular (d : PrimeScale.Data ι Circle) :=
  ∀ (Q : ℕ) (a : Fin Q), ∃ c : ℂ, ‖c‖ ≤ 1 ∧
    ∀ t : ℝ, Tendsto (classSum d Q a t) d.P (𝓝 (c/Q))

theorem unit_residues (d : PrimeScale.Data ι Circle) (a : Fin Q) (t : ℝ) :
    Tendsto (classSum (unit d) Q a t) d.P (𝓝 (1/(Q:ℂ))) := by
  have hu : TendsOne (unit d) := by
    intro n _
    simp only [unit,phaseAt,MonoidHom.one_apply,Circle.coe_one]
    exact tendsto_const_nhds
  exact hu.residues (unit_common d) (Nat.zero_lt_of_lt a.isLt) a t

theorem residue_norm (d : PrimeScale.Data ι Circle) (a : Fin Q) (t : ℝ) (i : ι) :
    ‖classSum d Q a t i‖ ≤ ‖classSum (unit d) Q a t i‖ := by
  simp only [classSum,average,norm_div,unit,byResidue,← sum_filter]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  simp [phaseAt,Circle.norm_coe]
  exact le_rfl

theorem Projection.regular (A : Projection) (hd : Coherent d χ) (hχ : A.get χ = 0) :
    Regular d := by
  intro Q a
  have hp : 0 < Q := Nat.zero_lt_of_lt a.isLt
  letI : NeZero Q := ⟨hp.ne'⟩
  obtain ⟨c,hc⟩ := A.residue_limit hd hχ a
  refine ⟨c*Q,?_,fun t => by rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp.ne')]; exact hc t⟩
  have hh := le_of_tendsto_of_tendsto (hc 0).norm (unit_residues d a 0).norm
    (Eventually.of_forall (residue_norm d a 0))
  rw [norm_div,norm_one,Complex.norm_natCast,le_div_iff₀ (by positivity)] at hh
  rw [norm_mul,Complex.norm_natCast]
  exact hh

theorem Regular.prefix (h : Regular d) (Q : ℕ) :
    ∃ c : Fin Q → ℂ, (∀ a, ‖c a‖ ≤ 1) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in (d.P : Filter ι), ∀ a : Fin Q, ∀ m ≤ ⌊d.N i⌋₊,
        ‖partialSum (centeredClass (d.η i) (c a) Q a) m‖ < ε*d.N i := by
  choose c hc ht using h Q
  refine ⟨c,hc,fun ε he => eventually_all.mpr fun a => ?_⟩
  have hz (t : ℝ) : Tendsto
      (fun i => average (d.length t i) (centeredClass (d.η i) (c a) Q a)) d.P (𝓝 0) := by
    have hh := (ht a t).sub ((unit_residues d a t).const_mul (c a))
    rw [← mul_div_assoc,mul_one,sub_self] at hh
    refine hh.congr' (Eventually.of_forall fun i => ?_)
    simp only [classSum,average,centeredClass,sum_sub_distrib,← mul_sum,sub_div,
      mul_div_assoc,PrimeScale.Data.length,unit]
  refine bounds_of_zero (d := d) ?_ hz he
  intro i n
  unfold centeredClass byResidue phaseAt
  split
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Circle.norm_coe,Circle.norm_coe,mul_one]
    linarith [hc a]
  simp

end Pythagorean.Drift

