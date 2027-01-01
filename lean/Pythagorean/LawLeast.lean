import Pythagorean.LawApproximation

/-!
# A least factor for a filtered family and the enlargement test
-/

noncomputable section

namespace Pythagorean.Relative

open MeasureTheory Set MeasurableSpace

variable {X Ω : Type} {W : MeasurableSpace X} [m : MeasurableSpace X] [MeasurableSpace Ω]
  {μ : Measure X} {ρ : Measure Ω} {S : Action μ} {π : Ω → X}
  {H : Set (Ω → ℝ)}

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

end Pythagorean.Relative

namespace Pythagorean.Relative.Family

open Set MeasureTheory MeasurableSpace

variable {ι : Type}
variable {X : Type} {W : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} {S : Action μ} {w : Family ι}

def ClosedFactor (S : Action μ) (w : Family ι) (W : MeasurableSpace X) : Prop :=
  letI : MeasurableSpace X := m
  W ≤ m ∧ S.Invariant W ∧ ∀ A, Approximable S w W A → MeasurableSet[W] A

abbrev least (S : Action μ) (w : Family ι) : MeasurableSpace X :=
  sInf {W | ClosedFactor (m := m) S w W}

theorem least_le (h : ClosedFactor S w W) : least S w ≤ W := sInf_le h

theorem least_closed (S : Action μ) (w : Family ι) : ClosedFactor S w (least S w) := by
  refine ⟨least_le ⟨le_rfl,fun q _ ha => (S.preserves q).measurable ha,fun _ ha => ha.1⟩,?_,?_⟩
  · intro q A ha
    apply measurableSet_sInf.mpr
    intro W hw
    let _ : MeasurableSpace X := m
    have h : ClosedFactor S w W := hw
    exact h.2.1 q A (least_le h A ha)
  · intro A ha
    apply measurableSet_sInf.mpr
    intro W hw
    let _ : MeasurableSpace X := m
    have h : ClosedFactor S w W := hw
    exact h.2.2 A (ha.mono (least_le h))

/-- A generated enlargement need not itself be closed under approximation. -/
abbrev enlarge (S : Action μ) (w : Family ι) (W : MeasurableSpace X) : MeasurableSpace X :=
  generateFrom {A | Approximable (m := m) S w W A}

theorem le_enlarge (hW : W ≤ m) (hi : S.Invariant W) : W ≤ enlarge S w W :=
  fun _ h => measurableSet_generateFrom (Approximable.of_base hW hi h)

theorem enlarge_le (S : Action μ) (w : Family ι) (W : MeasurableSpace X) :
    enlarge (m := m) S w W ≤ m :=
  generateFrom_le fun _ ha => (show Approximable (m := m) S w W _ from ha).1

theorem enlarge_invariant (hW : W ≤ m) (hi : S.Invariant W) :
    S.Invariant (enlarge S w W) := by
  intro q
  have ht : Measurable[enlarge S w W,enlarge S w W] (S.T q) := by
    apply Measurable.of_le_map
    apply generateFrom_le
    intro A ha
    change MeasurableSet[enlarge S w W] (S.T q ⁻¹' A)
    exact measurableSet_generateFrom ((show Approximable S w W A from ha).translate hW hi q)
  exact fun _ ha => ht ha

theorem approximable_pi [IsProbabilityMeasure μ] (S : Action μ) (w : Family ι)
    (W : MeasurableSpace X) : IsPiSystem {A | Approximable (m := m) S w W A} := by
  let _ : MeasurableSpace X := m
  intro A ha B hb _
  exact (show Approximable (m := m) S w W A from ha).inter hb

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {π : Ω → X}
  {H : Set (Ω → ℝ)}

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

end Pythagorean.Relative.Family
