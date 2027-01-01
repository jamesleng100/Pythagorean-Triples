import Pythagorean.FrameReturns

/-!
# A typical profile sees all open sets in the support of its law
-/

noncomputable section

namespace Pythagorean.Frames

open MeasureTheory Filter Set Sating
open scoped ENNReal

variable {A : System}



open TopologicalSpace Metric

variable {V I : Type} [MetricSpace V] [SecondCountableTopology V] [Countable I]
  {f : A.X → I → V}

def Visits (f : A.X → I → V) (a : A.X) : Prop :=
  ∀ B ∈ countableBasis (I → V), (f a ∈ B → A.μ (f ⁻¹' B) ≠ 0) ∧
    (A.μ (f ⁻¹' B) ≠ 0 → ∃ q, f (A.T.T q a) ∈ B)

theorem basic_visits (hf : ∀ i, StronglyMeasurable (fun x => f x i)) :
    ∀ᵐ a ∂A.μ, Visits f a := by
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI : Countable (countableBasis (I → V)) := (countable_countableBasis _).to_subtype
  have hm : Measurable f := measurable_pi_lambda _ fun i => (hf i).measurable
  have h (B : countableBasis (I → V)) :
      ∀ᵐ x ∂A.μ, (f x ∈ B.val → A.μ (f ⁻¹' B.val) ≠ 0) ∧
        (A.μ (f ⁻¹' B.val) ≠ 0 → ∃ q, f (A.T.T q x) ∈ B.val) := by
    by_cases hb : A.μ (f ⁻¹' B.val) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hb] with x hx
      exact ⟨fun h => (hx h).elim,fun h => (h hb).elim⟩
    have hB := (isBasis_countableBasis _).isOpen B.property
    filter_upwards [returns (A := A) (hm hB.measurableSet) hb] with x hx
    exact ⟨fun _ => hb,fun _ => hx⟩
  filter_upwards [ae_all_iff.mpr h] with x hx B hB
  exact hx ⟨B,hB⟩

variable {x a : A.X}

theorem simultaneous (ha : Visits f a) {S : Set (I → V)} (ho : IsOpen S) (hs : f a ∈ S) :
    A.μ (f ⁻¹' S) ≠ 0 := by
  obtain ⟨B,hB,hm,ht⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open hs ho
  exact fun h => (ha B hB).1 hm (measure_mono_null (preimage_mono ht) h)

theorem near_pair (ha : Visits f a) (i j : I) {ε : ℝ} (he : 0 < ε) :
    A.μ {x | dist (f x i) (f a i) < ε ∧ dist (f x j) (f a j) < ε} ≠ 0 := by
  have ho (l : I) : IsOpen {v : I → V | dist (v l) (f a l) < ε} :=
    isOpen_lt ((continuous_apply l).dist continuous_const) continuous_const
  exact simultaneous ha ((ho i).inter (ho j)) (by simp [he])

theorem single_cover (ha : Visits f a) (hx : Visits f x) (i : I) {ε : ℝ} (he : 0 < ε) :
    ∃ q, dist (f (A.T.T q a) i) (f x i) < ε := by
  have ho : IsOpen {v : I → V | dist (v i) (f x i) < ε} :=
    isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const
  obtain ⟨B,hB,hm,ht⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open
    (show f x ∈ {v : I → V | dist (v i) (f x i) < ε} from by simp [he]) ho
  obtain ⟨q,hq⟩ := (ha B hB).2 ((hx B hB).1 hm)
  exact ⟨q,ht hq⟩

end Pythagorean.Frames

