import Pythagorean.SignalUniform
import Pythagorean.SignalPrefixes
import Pythagorean.SignalProgression

/-!
# Centering a moving phase by its common interval mean
-/

noncomputable section

namespace Pythagorean.Signal

open Filter Finset Pythagorean.Cube Sieve
open scoped Topology

variable {ι : Type} {d : PrimeScale.Data ι Circle} {c : ℂ}

structure Flat (d : PrimeScale.Data ι Circle) (c : ℂ) : Prop where
  small : ‖c‖ ≤ 1
  axis : c = 0 ∨ TendsOne d
  classes : ∀ (Q : ℕ) (a : Fin Q) (t : ℝ),
    Tendsto (classSum d Q a t) d.P (𝓝 (c/Q))

theorem TendsOne.flat (h : TendsOne d) : ∃ c : ℂ, CommonMean d c ∧ Flat d c := by
  obtain ⟨c,hc,hh,hu⟩ := h.uniform
  exact ⟨c,hh,⟨hc,Or.inr h,hu⟩⟩

theorem Coherent.flat {χ : D →* Circle} (h : Coherent d χ) (hn : ¬ Pretends χ) : Flat d 0 := by
  refine ⟨by simp,Or.inl rfl,?_⟩
  intro Q a t
  rw [zero_div]
  have hh : Coherent (dilate d t) χ := h
  exact moving_cancel hh hn Q (Nat.zero_lt_of_lt a.isLt) a

def unit (d : PrimeScale.Data ι Circle) : PrimeScale.Data ι Circle :=
  {d with η := fun _ => 1}

theorem unit_common (d : PrimeScale.Data ι Circle) : CommonMean (unit d) 1 := by
  intro t
  have he := (Complex.continuous_ofReal.tendsto _).comp
    (PrimeScale.one_limit.comp (d.large t))
  simpa only [Function.comp_def,PrimeScale.Data.length,unit,average,phaseAt,MonoidHom.one_apply,Circle.coe_one,
    PrimeScale.mean,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_one] using he

def centeredClass (χ : D →* Circle) (c : ℂ) (Q a n : ℕ) :=
  byResidue χ Q a n - c * byResidue 1 Q a n

theorem Flat.residue_zero (h : Flat d c) (Q : ℕ) (a : Fin Q) (t : ℝ) :
    Tendsto (fun i => average (d.length t i) (centeredClass (d.η i) c Q a)) d.P (𝓝 0) := by
  have hu : TendsOne (unit d) := by
    intro n _
    simp only [unit,phaseAt,MonoidHom.one_apply,Circle.coe_one]
    exact tendsto_const_nhds
  have hh := (h.classes Q a t).sub ((hu.residues (unit_common d) (Nat.zero_lt_of_lt a.isLt)
    a t).const_mul c)
  rw [← mul_div_assoc,mul_one,sub_self] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  simp only [classSum,average,centeredClass,sum_sub_distrib,← mul_sum,sub_div,
    mul_div_assoc,PrimeScale.Data.length,unit]

theorem Flat.prefix (h : Flat d c) (Q : ℕ) (a : Fin Q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (d.P : Filter ι), ∀ m ≤ ⌊d.N i⌋₊,
      ‖partialSum (centeredClass (d.η i) c Q a) m‖ < ε*d.N i := by
  refine bounds_of_zero (d := d) ?_ (h.residue_zero Q a) he
  intro i n
  unfold centeredClass byResidue phaseAt
  split
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Circle.norm_coe,Circle.norm_coe,mul_one]
    linarith [h.small]
  simp

end Pythagorean.Signal

