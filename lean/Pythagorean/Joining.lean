import Mathlib

/-!
# Threefold self-joinings and rectangular tests
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory

abbrev Three (V : Type*) := V × V × V

variable {V : Type*}

def left (t : Three V) : V := t.1
def mid (t : Three V) : V := t.2.1
def right (t : Three V) : V := t.2.2

/-- The last two inputs are restricted to the same set. -/
def block (A B : Set V) : Set (Three V) :=
  {t | left t ∈ A ∧ mid t ∈ B ∧ right t ∈ B}

theorem block_inter (A B C : Set V) :
    block (A ∩ C) B = block A B ∩ left ⁻¹' C := by
  ext t
  simp only [block, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  tauto

variable [m : MeasurableSpace V]

theorem measurable_block {A B : Set V} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    MeasurableSet (block A B) :=
  (measurable_fst ha).inter
    (((measurable_fst.comp measurable_snd) hb).inter ((measurable_snd.comp measurable_snd) hb))

structure Joining (ν : Measure V) where
  law : Measure (Three V)
  [prob : IsProbabilityMeasure law]
  fst : MeasurePreserving left law ν
  snd : MeasurePreserving mid law ν
  thd : MeasurePreserving right law ν

attribute [instance] Joining.prob

namespace Joining

variable {ν : Measure V} (J : Joining ν)

/-- The weighted pair inequality with the first function equal to one. -/
def PairBound : Prop := ∀ B : Set V, MeasurableSet B → ν B ^ 2 ≤ J.law (block univ B)

/-- Independence of a first-coordinate event from equal rectangular tests
    of the other two coordinates. -/
def FirstIndependent (A : Set V) : Prop :=
  ∀ B : Set V, MeasurableSet B → J.law (block A B) = ν A * J.law (block univ B)

theorem positive_block {A B : Set V} (hp : J.PairBound) (hi : J.FirstIndependent A)
    (ha : 0 < ν A) (hb : 0 < ν B) (hm : MeasurableSet B) : 0 < J.law (block A B) := by
  rw [hi B hm]
  have hpos : 0 < ν B ^ 2 := pos_iff_ne_zero.mpr (pow_ne_zero _ hb.ne')
  exact pos_iff_ne_zero.mpr (mul_ne_zero ha.ne' (hpos.trans_le (hp B hm)).ne')

/-- Integrated formulation of the two separate conditional-law conclusions.
    The third coordinate need not be independent of the second given the first. -/
def StableFor (base : Set V → Prop) : Prop :=
  ∀ A B : Set V, MeasurableSet A → base B →
  ∀ f g : V → ℝ, Integrable f ν → Integrable g ν →
  (∀ L : Set V, base L → (∫ v in L, f v ∂ν) = ∫ v in L, g v ∂ν) →
    (∫ t in block A B, f (mid t) ∂J.law) = (∫ t in block A B, g (mid t) ∂J.law) ∧
    (∫ t in block A B, f (right t) ∂J.law) = ∫ t in block A B, g (right t) ∂J.law

def Stable (W : MeasurableSpace V) : Prop :=
  @StableFor V m ν J (fun A => MeasurableSet[W] A)

end Joining

end Pythagorean

