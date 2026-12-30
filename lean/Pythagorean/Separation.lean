import Pythagorean.Least

/-!
# Preserving a family of conditional means under enlargement

No separability hypothesis on the test family is needed. For any
increasing chain the union of the factors is a pi-system, so its
generated sigma-algebra still annihilates the family.
-/

noncomputable section

namespace Pythagorean.Relative

open MeasureTheory Set MeasurableSpace

variable {X Ω : Type} {W : MeasurableSpace X} [m : MeasurableSpace X] [MeasurableSpace Ω]
  {μ : Measure X} {ρ : Measure Ω} {S : Action μ} {π : Ω → X}
  {H : Set (Ω → ℝ)} {w : ℕ → Weights}

def Separated (ρ : Measure Ω) (π : Ω → X) (H : Set (Ω → ℝ)) (W : MeasurableSpace X) : Prop :=
  ∀ A, MeasurableSet[W] A → ∀ g ∈ H, (∫ t in π ⁻¹' A, g t ∂ρ) = 0

theorem separated_generate (hp : Measurable π)
    (hh : ∀ g ∈ H, Integrable g ρ ∧ (∫ t, g t ∂ρ) = 0)
    {D : Set (Set X)} (hd : IsPiSystem D) (hm : generateFrom D ≤ m)
    (h : ∀ A ∈ D, ∀ g ∈ H, (∫ t in π ⁻¹' A, g t ∂ρ) = 0) :
    Separated ρ π H (generateFrom D) := by
  intro A ha g hg
  obtain ⟨hi,hu⟩ := hh g hg
  refine MeasurableSpace.induction_on_inter
    (m := generateFrom D) (C := fun E _ => (∫ t in π ⁻¹' E, g t ∂ρ) = 0)
    rfl hd (by simp) (fun E he => h E he g hg) ?_ ?_ A ha
  · intro E he ih
    rw [preimage_compl,setIntegral_compl (hp (hm _ he)) hi,hu,ih,sub_self]
  · intro E hdisj hE ih
    have hdisj' : Pairwise (Function.onFun Disjoint (fun i => π ⁻¹' E i)) :=
      fun _ _ hne => (hdisj hne).preimage _
    rw [preimage_iUnion,integral_iUnion (fun i => hp (hm _ (hE i))) hdisj' hi.integrableOn]
    simp only [ih,tsum_zero]

def admissible (S : Action μ) (ρ : Measure Ω) (π : Ω → X) (H : Set (Ω → ℝ)) :
    Set (MeasurableSpace X) :=
  {W | W ≤ m ∧ Action.Invariant (m := m) S W ∧ Separated ρ π H W}

theorem maximal_separated (S : Action μ) (hp : Measurable π)
    (hh : ∀ g ∈ H, Integrable g ρ ∧ (∫ t, g t ∂ρ) = 0) :
    ∃ W, Maximal (· ∈ admissible S ρ π H) W := by
  apply zorn_le₀
  intro c hc hchain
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

theorem separated_least [IsProbabilityMeasure μ] (hp : Measurable π)
    (hh : ∀ g ∈ H, Integrable g ρ ∧ (∫ t, g t ∂ρ) = 0)
    (hg : ∀ W ∈ admissible S ρ π H, ∀ A, Approximable (m := m) S w W A →
      ∀ g ∈ H, (∫ t in π ⁻¹' A, g t ∂ρ) = 0) :
    Separated ρ π H (least S w) := by
  obtain ⟨W,hW,hmax⟩ := maximal_separated S hp hh
  let _ : MeasurableSpace X := m
  have hinc : W ≤ enlarge S w W := le_enlarge hW.1 hW.2.1
  have he : enlarge S w W ∈ admissible S ρ π H :=
    ⟨enlarge_le S w W,enlarge_invariant hW.1 hW.2.1,
      separated_generate hp hh (approximable_pi S w W) (enlarge_le S w W) (hg W hW)⟩
  have hw' : ClosedFactor S w W :=
    ⟨hW.1,hW.2.1,fun _ ha => hmax he hinc _ (measurableSet_generateFrom ha)⟩
  exact fun A ha => hW.2.2 A (least_le hw' A ha)

end Pythagorean.Relative
