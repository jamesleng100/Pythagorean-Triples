import Pythagorean.Mean
import Pythagorean.Mixing

/-!
# Relative finite approximation along a filtered family of ratios

The order of the successive limits is part of the data. The number of
templates is fixed before the limiting index, and the selectors may use
the base coordinate. This covers the second leg as well as the ratio
of the legs.
-/

noncomputable section

namespace Pythagorean

open Filter Set MeasureTheory MeasurableSpace
open scoped symmDiff

def legRatio (p : Param) : D := posNat p.first / posNat p.second

namespace Relative

section Selectors

variable {X I : Type} {W Z : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {S : Action μ} {w : ℕ → Weights}
  {A B : Set X}

def select (E : I → Set X) (b : X → I) : Set X := {x | x ∈ E (b x)}

omit m in
theorem select_union (E : I → Set X) (b : X → I) :
    select E b = ⋃ i, {x | b x = i} ∩ E i := by
  ext x
  simp [select]

theorem select_measurable [Finite I] {E : I → Set X} {b : X → I}
    (he : ∀ i, MeasurableSet (E i)) (hb : ∀ i, MeasurableSet {x | b x = i}) :
    MeasurableSet (select E b) := by
  rw [select_union]
  exact MeasurableSet.iUnion fun i => (hb i).inter (he i)

end Selectors

structure Family (ι : Type) where
  u : ι → Weights
  lim : Filter ι
  r : Param → D
  [proper : lim.NeBot]

attribute [instance] Family.proper

namespace Family

variable {ι : Type}
variable {X I : Type} {W Z : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {S : Action μ} {w : Family ι}
  {A B : Set X}

def Approximable (S : Action μ) (w : Family ι) (W : MeasurableSpace X)
    (A : Set X) : Prop :=
  letI : MeasurableSpace X := m
  MeasurableSet A ∧ ∀ ε : ℝ, 0 < ε → ∃ I : Type, Finite I ∧ ∀ᶠ N in w.lim,
    ∃ (E : I → Set X) (b : Param → X → I), (∀ i, MeasurableSet (E i)) ∧
      (∀ p i, MeasurableSet[W] {x | b p x = i}) ∧
      (w.u N).mean (fun p => μ.real ((S.T (w.r p) ⁻¹' A) ∆ select E (b p))) < ε

omit [IsProbabilityMeasure μ] in
theorem Approximable.of_base (hW : W ≤ m) (hi : S.Invariant W) (ha : MeasurableSet[W] A) :
    Approximable S w W A := by
  classical
  refine ⟨hW _ ha,fun ε he => ⟨Bool,inferInstance,Eventually.of_forall fun N => ?_⟩⟩
  let b := fun p x => decide (S.T (w.r p) x ∈ A)
  let E := fun i : Bool => if i then (univ : Set X) else ∅
  refine ⟨E,b,?_,?_,?_⟩
  · intro i
    cases i <;> simp [E]
  · intro p i
    cases i
    · have h : {x | b p x = false} = (S.T (w.r p) ⁻¹' A)ᶜ := by ext; simp [b]
      rw [h]
      exact (hi _ _ ha).compl
    · have h : {x | b p x = true} = S.T (w.r p) ⁻¹' A := by ext; simp [b]
      rw [h]
      exact hi _ _ ha
  · have hs (p : Param) : select E (b p) = S.T (w.r p) ⁻¹' A := by
      ext x
      by_cases hx : S.T (w.r p) x ∈ A <;> simp [select,E,b,hx]
    simp [hs,he]

omit [IsProbabilityMeasure μ] in
theorem Approximable.mono (ha : Approximable S w W A)
    (hle : W ≤ Z) : Approximable S w Z A := by
  refine ⟨ha.1,fun ε he => ?_⟩
  obtain ⟨I,hI,h⟩ := ha.2 ε he
  refine ⟨I,hI,?_⟩
  filter_upwards [h] with N hN
  obtain ⟨E,b,hE,hb,herr⟩ := hN
  exact ⟨E,b,hE,fun p i => hle _ (hb p i),herr⟩

theorem Approximable.inter (ha : Approximable S w W A) (hb : Approximable S w W B) :
    Approximable S w W (A ∩ B) := by
  refine ⟨ha.1.inter hb.1,fun ε he => ?_⟩
  obtain ⟨I,hI,h⟩ := ha.2 _ (half_pos he)
  obtain ⟨K,hK,h'⟩ := hb.2 _ (half_pos he)
  refine ⟨I × K,inferInstance,?_⟩
  filter_upwards [h,h'] with N hN hN'
  obtain ⟨E,b,hE,hb',he₁⟩ := hN
  obtain ⟨D,c,hD,hc,he₂⟩ := hN'
  refine ⟨fun a => E a.1 ∩ D a.2,fun p x => (b p x,c p x),
    fun _ => (hE _).inter (hD _),?_,?_⟩
  · rintro p ⟨i,k⟩
    simpa only [Prod.mk.injEq,ofPred_and] using (hb' p i).inter (hc p k)
  · have hm := add_lt_add he₁ he₂
    rw [add_halves,← Weights.mean_add] at hm
    refine lt_of_le_of_lt ((w.u N).mean_mono fun p => ?_) hm
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro x hx
    simp only [mem_symmDiff,mem_preimage,mem_inter_iff,mem_union,select,mem_ofPred_eq] at hx ⊢
    tauto

omit [IsProbabilityMeasure μ] in
theorem Approximable.translate (ha : Approximable S w W A)
    (hW : W ≤ m) (hi : S.Invariant W) (q : D) :
    Approximable S w W (S.T q ⁻¹' A) := by
  refine ⟨(S.preserves q).measurable ha.1,fun ε he => ?_⟩
  obtain ⟨I,hI,h⟩ := ha.2 ε he
  refine ⟨I,hI,?_⟩
  filter_upwards [h] with N hN
  obtain ⟨E,b,hE,hb,herr⟩ := hN
  refine ⟨fun i => S.T q ⁻¹' E i,fun p => b p ∘ S.T q,fun i => (S.preserves q).measurable (hE i),
    fun p i => hi q _ (hb p i),?_⟩
  refine lt_of_eq_of_lt ((w.u N).mean_congr fun p _ => ?_) herr
  have hs : MeasurableSet (select E (b p)) :=
    select_measurable hE (fun i => hW _ (hb p i))
  have heq : (S.T (w.r p) ⁻¹' (S.T q ⁻¹' A)) ∆
      select (fun i => S.T q ⁻¹' E i) (b p ∘ S.T q) =
      S.T q ⁻¹' ((S.T (w.r p) ⁻¹' A) ∆ select E (b p)) := by
    ext x
    simp only [mem_symmDiff,mem_preimage,select,mem_ofPred_eq,Function.comp_apply,← S.mul]
    rw [mul_comm q]
  rw [heq]
  exact congrArg ENNReal.toReal ((S.preserves q).measure_preimage
    (((S.preserves _).measurable ha.1).symmDiff hs).nullMeasurableSet)

end Family

end Relative

end Pythagorean
