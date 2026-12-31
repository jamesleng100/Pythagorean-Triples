import Pythagorean.Truncate
import Pythagorean.BoundedLp

/-!
# The sigma algebra whose event vectors are fixed by the averages
-/

noncomputable section

namespace Pythagorean.Spectrum

open MeasureTheory Filter Set Pythagorean.Spectrum.Unitary
open scoped Topology

variable {X ι : Type} [m : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {S : Action μ} {u : ι → Weights} {F : Filter ι} {r : Param → D}
  {A B : Set X}

def FixedEvent (S : Action μ) (u : ι → Weights) (F : Filter ι) (r : Param → D) (A : Set X) : Prop :=
  ∃ ha : MeasurableSet A, S.koopman.Fixed u F r (event μ ha)

theorem FixedEvent.empty : FixedEvent S u F r ∅ := by
  refine ⟨MeasurableSet.empty,fixed_of_invariant fun q => ?_⟩
  rw [S.koopman_indicator]

theorem FixedEvent.compl (ha : FixedEvent S u F r A) : FixedEvent S u F r Aᶜ := by
  obtain ⟨ha,hf⟩ := ha
  have he : event μ ha.compl = oneVec μ - event μ ha := by
    apply Lp.ext
    filter_upwards [event_apply (μ := μ) ha.compl,one_apply (μ := μ),event_apply (μ := μ) ha,
      Lp.coeFn_sub (oneVec μ) (event μ ha)] with x h₁ h₂ h₃ h₄
    simp only [h₁,h₄,Pi.sub_apply,h₂,h₃]
    by_cases hx : x ∈ A <;> simp [hx]
  exact ⟨ha.compl,he.symm ▸ Fixed.one.sub hf⟩

theorem FixedEvent.inter (ha : FixedEvent S u F r A) (hb : FixedEvent S u F r B) :
    FixedEvent S u F r (A ∩ B) := by
  obtain ⟨ha,hf⟩ := ha
  obtain ⟨hb,hg⟩ := hb
  have he : event μ (ha.inter hb) = minimum (event μ ha) (event μ hb) := by
    apply Lp.ext
    filter_upwards [event_apply (μ := μ) (ha.inter hb),event_apply (μ := μ) ha,
      event_apply (μ := μ) hb,minimum_apply (event μ ha) (event μ hb)] with x h₁ h₂ h₃ h₄
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [h₁,h₂,h₃,h₄,hx,hy]
  exact ⟨ha.inter hb,he.symm ▸ hf.minimum hg⟩

theorem FixedEvent.union (ha : FixedEvent S u F r A) (hb : FixedEvent S u F r B) :
    FixedEvent S u F r (A ∪ B) := by
  simpa only [compl_inter,compl_compl] using (ha.compl.inter hb.compl).compl

omit m [IsFiniteMeasure μ] in
theorem indicator_bounds (A : Set X) (x : X) :
    A.indicator (fun _ => (1:ℝ)) x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ A <;> simp [h]

theorem FixedEvent.iUnion {A : ℕ → Set X} (h : ∀ n, FixedEvent S u F r (A n)) :
    FixedEvent S u F r (⋃ n, A n) := by
  have hf (s : Finset ℕ) : FixedEvent S u F r (⋃ n ∈ s, A n) := by
    induction s using Finset.induction_on with
    | empty => simpa using (FixedEvent.empty (S := S) (u := u) (F := F) (r := r))
    | @insert n s hn ih => simpa using (h n).union ih
  let B := fun k => ⋃ n ∈ Finset.range k, A n
  have hB (k) : ∃ hb : MeasurableSet (B k), S.koopman.Fixed u F r (event μ hb) :=
    hf (Finset.range k)
  choose hb hfix using hB
  have ha : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion fun n => (h n).choose
  refine ⟨ha,Fixed.closed hfix (bounded_lp_limit (fun k => event_apply (hb k))
    (event_apply ha) (fun k => indicator_bounds (B k)) (indicator_bounds _) ?_)⟩
  intro x
  by_cases hx : x ∈ ⋃ n, A n
  · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    filter_upwards [eventually_gt_atTop n] with k hk
    have hy : x ∈ B k := mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr hk,hn⟩
    rw [indicator_of_mem hy,indicator_of_mem hx]
  · filter_upwards with k
    have hy : x ∉ B k := fun hh => by
      obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp hh
      exact hx (mem_iUnion.mpr ⟨n,hn⟩)
    rw [indicator_of_notMem hy,indicator_of_notMem hx]

abbrev factor (S : Action μ) (u : ι → Weights) (F : Filter ι) (r : Param → D) :
    MeasurableSpace X where
  MeasurableSet' := FixedEvent S u F r
  measurableSet_empty := FixedEvent.empty
  measurableSet_compl _ := FixedEvent.compl
  measurableSet_iUnion _ := FixedEvent.iUnion

theorem factor_le : factor S u F r ≤ m := fun _ ha => (show FixedEvent S u F r _ from ha).choose

end Pythagorean.Spectrum
