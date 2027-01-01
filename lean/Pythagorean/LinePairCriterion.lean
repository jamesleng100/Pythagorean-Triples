import Pythagorean.LineSignal
import Pythagorean.LineEscape
import Pythagorean.SatingCriterion

/-!
# A two-line criterion for partition regularity

The labels and their transport may be chosen separately for each surviving
test. Escape, a third label, the square lists and a simultaneous countable
choice of lists are all consequences.
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Labels Sating Successive Sieve

structure Transport (B : System) where
  A : Type
  [add : AddCommGroup A]
  [count : Countable A]
  [meas : MeasurableSpace A]
  [single : MeasurableSingletonClass A]
  H : Type
  [group : Group H]
  Λ : Type
  [comm : CommGroup Λ]
  [cq : Countable Λ]
  σ : H →* Λ
  γ : D → Λ
  R : H →* AddAut A
  L : Finset H
  h : D → B.X → H
  F : A → B.X → Circle
  line : LineLaw B.T R h F B.U
  zero : ∀ v, v ≠ 0 → ZeroLine B.μ B.U (F v)
  onto : Function.Surjective σ
  small : SmallKernel σ R
  near : ∀ q, ∀ᵐ y ∂B.μ, Near σ γ L q (h q y)
  one : ∀ᵐ y ∂B.μ, h 1 y = 1
  mul : ∀ q r, ∀ᵐ y ∂B.μ, h (q*r) y = h r y * h q (B.T.T r y)

attribute [instance] Transport.add Transport.count Transport.meas Transport.single
  Transport.group Transport.comm Transport.cq

variable {P : Ultrafilter Five}

theorem Transport.visible {B : System} (d : Transport B) (hs : Cube.Structure)
    (hp : (P : Filter Five) ≤ five) {x z : d.A}
    (ht : PairSignal B.T weights P (d.F x) (d.F z) B.U) : Visible B.T (d.F z) B.U := by
  obtain ⟨t,hr⟩ := ht.relation_exists d.line B.closed.1 d.zero d.near
  have he := escape d.line hs hp B.closed d.zero d.onto d.small d.near d.mul
  exact (hs.kernel hp d.σ d.γ d.R d.small he).visible d.near B.closed.1 B.closed.2.1
    B.ergodic d.one d.mul d.line hr

def PairProblem (P : Ultrafilter Five) : Prop :=
  ∀ B : System, B.Sated P → ∀ f : B.X → ℝ, Integrable f B.μ → Centered B.μ B.U f →
    (∀ᵐ y ∂B.μ, |f y| ≤ 1) → Survives B.T weights P f →
    ∃ (d : Transport B) (x z : d.A), PairSignal B.T weights P (d.F x) (d.F z) B.U ∧
      ¬ Centered B.μ (onePhase B.U (d.F z)) f

theorem single_of_pairs (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (he : PairProblem P) : SingleProblem P Circle := by
  intro B hb f hf hz hu ht
  obtain ⟨d,x,z,ha,hh⟩ := he B hb f hf hz hu ht
  exact ⟨d.F z,d.visible hs hp ha,hh⟩

theorem partitionRegular_of_pairs (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (he : PairProblem P) : PartitionRegular :=
  partitionRegular_of_single hs hp (single_of_pairs hs hp he)

theorem partitionRegular_of_all_pairs (hs : Cube.Structure)
    (he : ∀ P : Ultrafilter Five, (P : Filter Five) ≤ five → PairProblem P) :
    PartitionRegular :=
  partitionRegular_of_pairs hs (Ultrafilter.of_le five)
    (he (Ultrafilter.of five) (Ultrafilter.of_le five))

end Pythagorean.Lines

