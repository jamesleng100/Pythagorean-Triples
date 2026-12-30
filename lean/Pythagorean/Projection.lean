import Pythagorean.Palette

/-!
# Conditional colour projections

The energy identity on every base event follows from the conditional
expectation pull-out theorem. A colour of zero conditional mass is absent
almost surely over that part of the base.
-/

noncomputable section

namespace Pythagorean.Reference

open Set MeasureTheory Filter
open scoped ENNReal

variable {V : Type*} {W Z : MeasurableSpace V} [m : MeasurableSpace V] {ν : Measure V} [IsFiniteMeasure ν]
  {r : ℕ}

def flag (C : V → Fin r) (a : Fin r) : V → ℝ :=
  {v | C v = a}.indicator (fun _ => 1)

variable {C : V → Fin r}

omit m in
theorem flag_bounds (C : V → Fin r) (a : Fin r) (v : V) : flag C a v ∈ Icc (0:ℝ) 1 := by
  by_cases hv : C v = a <;> simp [flag, hv]

theorem flag_integrable (hc : Measurable C) (a : Fin r) : Integrable (flag C a) ν :=
  (integrable_const _).indicator (measurableSet_eq_fun hc measurable_const)

theorem projection_bounds (hZ : Z ≤ m) (hc : Measurable C) (a : Fin r) :
    ∀ᵐ v ∂ν, (ν[flag C a | Z]) v ∈ Icc (0:ℝ) 1 := by
  have hn : 0 ≤ᵐ[ν] flag C a := Eventually.of_forall fun v => (flag_bounds C a v).1
  have hu : flag C a ≤ᵐ[ν] (fun _ => (1:ℝ)) :=
    Eventually.of_forall fun v => (flag_bounds C a v).2
  have h : ν[flag C a | Z] ≤ᵐ[ν] ν[fun _ => (1:ℝ) | Z] :=
    condExp_mono (flag_integrable hc a) (integrable_const _) hu
  rw [condExp_const hZ] at h
  exact (condExp_nonneg (m := Z) hn).and h

theorem flag_product {p : V → ℝ} (hp : Integrable p ν) (hc : Measurable C)
    (a : Fin r) : Integrable (fun v => p v * flag C a v) ν := by
  refine hp.mul_bdd (c := 1) (flag_integrable hc a).aestronglyMeasurable ?_
  exact Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (flag_bounds C a v).1]
    exact (flag_bounds C a v).2

theorem projection_square (hZ : Z ≤ m) (hc : Measurable C) (a : Fin r) :
    Integrable (fun v => ((ν[flag C a | Z]) v)^2) ν := by
  simp only [sq]
  refine integrable_condExp.mul_bdd (c := 1) integrable_condExp.aestronglyMeasurable ?_
  filter_upwards [projection_bounds (ν := ν) hZ hc a] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg hv.1]
  exact hv.2

theorem projection_identity (hZ : Z ≤ m) (hc : Measurable C) (a : Fin r)
    {L : Set V} (hl : MeasurableSet[Z] L) :
    (∫ v in L, (ν[flag C a | Z]) v * flag C a v ∂ν) =
      ∫ v in L, ((ν[flag C a | Z]) v)^2 ∂ν := by
  let p := ν[flag C a | Z]
  have hp : Integrable (p * flag C a) ν := flag_product integrable_condExp hc a
  have he : ν[p * flag C a | Z] =ᵐ[ν] p * p :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hp (flag_integrable hc a)
  change (∫ v in L, (p * flag C a) v ∂ν) = _
  rw [← setIntegral_condExp hZ hp hl]
  exact integral_congr_ae (ae_restrict_of_ae (he.mono fun v hv => by
    simpa only [p, Pi.mul_apply, sq] using hv))

/-- Conditional means of the colour tests on a possibly smaller base. -/
structure Means (ν : Measure V) (W : MeasurableSpace V) (C : V → Fin r)
    (d : Fin r → V → ℝ) : Prop where
  measurable : ∀ i, Measurable[W, borel ℝ] (d i)
  integrable : ∀ i, Integrable (d i) ν
  integral : ∀ i L, MeasurableSet[W] L →
    (∫ v in L, flag C i v ∂ν) = ∫ v in L, d i v ∂ν

variable {d : Fin r → V → ℝ}

theorem Means.support (hd : Means ν W C d) (hc : Measurable C) :
    ∀ᵐ v ∂ν, ∀ i, C v = i → d i v ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  let L := {v | d i v = 0}
  have hl : MeasurableSet[W] L := measurableSet_eq_fun (hd.measurable i) measurable_const
  have h := hd.integral i L hl
  have hz : (∫ v in L, d i v ∂ν) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hv => hv
  rw [hz, flag, setIntegral_indicator (measurableSet_eq_fun hc measurable_const),
    setIntegral_const, smul_eq_mul, mul_one] at h
  have he : ν (L ∩ {v | C v = i}) = 0 := by
    exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  refine measure_mono_null ?_ he
  intro v hv
  by_cases e : C v = i
  · exact ⟨Classical.byContradiction fun ne => hv (fun _ => ne), e⟩
  · exact False.elim (hv fun hci => (e hci).elim)

theorem Means.palette_support (hd : Means ν W C d) (hc : Measurable C)
    (I : Set (Fin r)) (δ : ℝ) :
    ∀ᵐ v ∂ν, v ∈ palette d I δ → C v ∈ I := by
  filter_upwards [hd.support hc] with v hv h
  exact Classical.byContradiction fun hi => hv (C v) rfl (h.2 _ hi)

end Pythagorean.Reference
