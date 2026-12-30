import Pythagorean.Fibres
import Pythagorean.Extension

/-!
# The base sigma-algebra on the relative copy

The base records the reference point and the base of the second point.
They agree on the common factor almost surely. Keeping both coordinates
in the sigma-algebra makes the factor maps everywhere measurable.
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory MeasurableSpace

theorem Relative.measurable_joint {V Y E : Type*} {W : MeasurableSpace V}
    {Z : MeasurableSpace Y} {m : MeasurableSpace E} {π : V → Y} {g : E → V}
    (hg : Measurable[m,W] g) (hp : Measurable[m,Z] (π ∘ g)) :
    Measurable[m,joint W Z π] g := by
  apply Measurable.of_le_map
  have hp' : Measurable[m.map g,Z] π := by
    apply Measurable.of_comap_le
    rw [← comap_le_iff_le_map, comap_comp]
    exact hp.comap_le
  exact joint_le (m := m.map g) (n := Z) hg.le_map le_rfl hp'

namespace Copy

variable {R Y : Type*} {U : MeasurableSpace Y} [m : MeasurableSpace R]
  [n : MeasurableSpace Y] {η : Measure R} {μ : Measure Y} {π : R → Y}
  {S : Action η} {T : Action μ}

abbrev factor (R : Type*) [MeasurableSpace R] (U : MeasurableSpace Y) :
    MeasurableSpace (R × Y) := Relative.joint (firstFactor R Y) U Prod.snd

omit n in
theorem first_measurable :
    Measurable[factor R U,m] Prod.fst :=
  Measurable.of_comap_le (Relative.base_le (firstFactor R Y) U Prod.snd)

omit n in
theorem second_measurable :
    Measurable[factor R U,U] Prod.snd :=
  Relative.measurable_proj (firstFactor R Y) U Prod.snd

theorem factor_le (hu : U ≤ n) : factor R U ≤ (inferInstance : MeasurableSpace (R × Y)) :=
  Relative.joint_le measurable_fst.comap_le hu measurable_snd

omit n in
theorem code_factor {K : Type*} [k : MeasurableSpace K] {c : Y → K}
    (hc : U ≤ k.comap c) :
    factor R U ≤ (inferInstance : MeasurableSpace (R × K)).comap
      (fun v : R × Y => (v.1, c v.2)) := by
  let f := fun v : R × Y => (v.1, c v.2)
  let M := (inferInstance : MeasurableSpace (R × K)).comap f
  have hm : Measurable[M,inferInstance] f := Measurable.of_comap_le le_rfl
  have h2 : Measurable[M,U] Prod.snd := by
    refine Measurable.of_comap_le ((comap_mono hc).trans ?_)
    rw [comap_comp]
    exact (measurable_snd.comp hm).comap_le
  exact Relative.joint_le (m := M) (n := U) (measurable_fst.comp hm).comap_le le_rfl h2

variable [StandardBorelSpace Y] [IsProbabilityMeasure η] [IsProbabilityMeasure μ]

theorem Base.law_over_factor (h : Base η μ π U) :
    Relative.PreservesLaw h.law μ Prod.snd (factor R U) U :=
  fun _ hf hc => h.preservesLaw.centered_joint measurable_fst.comap_le le_rfl h.le h.second hf hc

theorem Base.invariant (h : Base η μ π U) (hi : T.Invariant U)
    (he : ∀ q, ∀ᵐ w ∂η, π (S.T q w) = T.T q (π w)) :
    (h.action hi he).Invariant (factor R U) := by
  intro q
  have h1 : Measurable[factor R U,m] (S.T q ∘ Prod.fst) :=
    (S.preserves q).measurable.comp first_measurable
  have h2 : Measurable[factor R U,U] (T.T q ∘ Prod.snd) :=
    (show Measurable[U,U] (T.T q) from fun _ hs => hi _ _ hs).comp second_measurable
  have h3 : Measurable[factor R U,firstFactor R Y] ((h.action hi he).T q) := by
    apply Measurable.of_comap_le
    rw [firstFactor,comap_comp]
    exact h1.comap_le
  have ht : Measurable[factor R U, factor R U] ((h.action hi he).T q) :=
    Relative.measurable_joint h3 h2
  exact fun _ hs => ht hs

end Copy

end Pythagorean

