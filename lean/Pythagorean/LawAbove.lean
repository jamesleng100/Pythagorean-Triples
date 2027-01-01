import Pythagorean.LawLeast

/-!
# The least relatively closed factor above a given factor
-/

noncomputable section

namespace Pythagorean.Relative.Family

open Set MeasureTheory MeasurableSpace

variable {ι X Ω : Type} {U W : MeasurableSpace X} [m : MeasurableSpace X]
  [MeasurableSpace Ω] {μ : Measure X} {ρ : Measure Ω} {S : Action μ}
  {w : Family ι} {π : Ω → X} {H : Set (Ω → ℝ)}

abbrev above (S : Action μ) (w : Family ι) (U : MeasurableSpace X) :=
  sInf {V | U ≤ V ∧ ClosedFactor (m := m) S w V}

theorem le_over : U ≤ above S w U := le_sInf fun _ h => h.1

theorem over_le (h : U ≤ W) (hc : ClosedFactor S w W) : above S w U ≤ W :=
  sInf_le ⟨h,hc⟩

theorem over_closed (hu : U ≤ m) (S : Action μ) (w : Family ι) :
    ClosedFactor S w (above S w U) := by
  refine ⟨over_le hu ⟨le_rfl,fun q _ ha => (S.preserves q).measurable ha,fun _ ha => ha.1⟩,?_,?_⟩
  · intro q A ha
    apply measurableSet_sInf.mpr
    intro W hw
    let _ : MeasurableSpace X := m
    have h : U ≤ W ∧ ClosedFactor S w W := hw
    exact h.2.2.1 q A (over_le h.1 h.2 A ha)
  intro A ha
  apply measurableSet_sInf.mpr
  intro W hw
  let _ : MeasurableSpace X := m
  have h : U ≤ W ∧ ClosedFactor S w W := hw
  exact h.2.2.2 A (ha.mono (over_le h.1 h.2))

theorem maximal_above (hp : Measurable π)
    (hh : ∀ g ∈ H, Integrable g ρ ∧ (∫ t, g t ∂ρ) = 0)
    (hu : U ∈ admissible S ρ π H) :
    ∃ W, U ≤ W ∧ Maximal (· ∈ admissible S ρ π H) W := by
  refine zorn_le_nonempty₀ _ ?_ U hu
  intro c hc hchain _ _
  let _ : MeasurableSpace X := m
  let D := {A : Set X | ∃ W ∈ c, MeasurableSet[W] A}
  have hd : IsPiSystem D := by
    rintro A ⟨W,hW,ha⟩ B ⟨Z,hZ,hb⟩ _
    rcases hchain.total hW hZ with h | h
    · exact ⟨Z,hZ,(h _ ha).inter hb⟩
    · exact ⟨W,hW,ha.inter (h _ hb)⟩
  have hm : generateFrom D ≤ m := by
    apply generateFrom_le
    rintro A ⟨W,hW,ha⟩
    exact (hc hW).1 A ha
  refine ⟨generateFrom D,⟨hm,?_,separated_generate hp hh hd hm ?_⟩,?_⟩
  · intro q
    have ht : Measurable[generateFrom D,generateFrom D] (S.T q) := by
      apply Measurable.of_le_map
      apply generateFrom_le
      rintro A ⟨W,hW,ha⟩
      let _ : MeasurableSpace X := m
      change MeasurableSet[generateFrom D] (S.T q ⁻¹' A)
      exact measurableSet_generateFrom ⟨W,hW,(hc hW).2.1 q A ha⟩
    exact fun _ ha => ht ha
  · rintro A ⟨W,hW,ha⟩
    exact (hc hW).2.2 A ha
  · intro W hW A ha
    exact measurableSet_generateFrom ⟨W,hW,ha⟩

theorem separated_over [IsProbabilityMeasure μ] (hp : Measurable π)
    (hh : ∀ g ∈ H, Integrable g ρ ∧ (∫ t, g t ∂ρ) = 0)
    (hu : U ∈ admissible S ρ π H)
    (hg : ∀ W ∈ admissible S ρ π H, U ≤ W → ∀ A, Approximable (m := m) S w W A →
      ∀ g ∈ H, (∫ t in π ⁻¹' A, g t ∂ρ) = 0) :
    Separated ρ π H (above S w U) := by
  obtain ⟨W,hU,hW,hmax⟩ := maximal_above hp hh hu
  let _ : MeasurableSpace X := m
  have hinc : W ≤ enlarge S w W := le_enlarge hW.1 hW.2.1
  have he : enlarge S w W ∈ admissible S ρ π H :=
    ⟨enlarge_le S w W,enlarge_invariant hW.1 hW.2.1,
      separated_generate hp hh (approximable_pi S w W) (enlarge_le S w W) (hg W hW hU)⟩
  have hw' : ClosedFactor S w W :=
    ⟨hW.1,hW.2.1,fun _ ha => hmax he hinc _ (measurableSet_generateFrom ha)⟩
  exact fun A ha => hW.2.2 A (over_le hU hw' A ha)

end Pythagorean.Relative.Family

