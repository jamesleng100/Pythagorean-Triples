import Pythagorean.Joining
import Pythagorean.Setwise

/-!
# Integrable one-slot tests on rectangles
-/

noncomputable section

namespace Pythagorean.Joining

open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {V ι : Type*} [MeasurableSpace V] {ν : Measure V} [IsFiniteMeasure ν]
  {u : ι → Joining ν} {J : Joining ν} {F : Filter ι}

def Boxes (u : ι → Joining ν) (F : Filter ι) (J : Joining ν) : Prop :=
  ∀ A B C : Set V, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    Tendsto (fun i => (u i).law (A ×ˢ (B ×ˢ C))) F (𝓝 (J.law (A ×ˢ (B ×ˢ C))))

theorem test_slot {π : Three V → V} {E : Set (Three V)}
    (hπ : ∀ L : Joining ν, MeasurePreserving π L.law ν)
    (h : ∀ A : Set V, MeasurableSet A →
      Tendsto (fun i => (u i).law ((π ⁻¹' A) ∩ E)) F (𝓝 (J.law ((π ⁻¹' A) ∩ E))))
    {f : V → ℝ} (hf : Integrable f ν) :
    Tendsto (fun i => ∫ t in E, f (π t) ∂(u i).law) F (𝓝 (∫ t in E, f (π t) ∂J.law)) := by
  let P : Joining ν → Measure V := fun L => (L.law.restrict E).map π
  have hle (L : Joining ν) : P L ≤ ν :=
    (Measure.map_mono Measure.restrict_le_self (hπ L).measurable).trans_eq (hπ L).map_eq
  have he (L : Joining ν) (A : Set V) (ha : MeasurableSet A) :
      P L A = L.law ((π ⁻¹' A) ∩ E) := by
    unfold P
    rw [Measure.map_apply (hπ L).measurable ha, Measure.restrict_apply ((hπ L).measurable ha)]
  have ht (A : Set V) (ha : MeasurableSet A) :
      Tendsto (fun i => P (u i) A) F (𝓝 (P J A)) := by
    simp only [he _ _ ha]
    exact h A ha
  have hint (L : Joining ν) : (∫ t in E, f (π t) ∂L.law) = ∫ v, f v ∂P L := by
    exact (integral_map (hπ L).measurable.aemeasurable
      (hf.mono_measure (hle L)).aestronglyMeasurable).symm
  simp only [hint]
  exact tendsto_integral_setwise (fun i => hle (u i)) (hle J) ht hf

theorem Boxes.mid_integral (h : Boxes u F J) {A B C : Set V}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    {f : V → ℝ} (hf : Integrable f ν) :
    Tendsto (fun i => ∫ t in A ×ˢ (B ×ˢ C), f (mid t) ∂(u i).law)
      F (𝓝 (∫ t in A ×ˢ (B ×ˢ C), f (mid t) ∂J.law)) := by
  refine test_slot (π := mid) (fun L => L.snd) ?_ hf
  intro U hu
  have he : (mid ⁻¹' U) ∩ A ×ˢ (B ×ˢ C) = A ×ˢ ((U ∩ B) ×ˢ C) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_prod, mid]
    tauto
  rw [he]
  exact h A _ C ha (hu.inter hb) hc

theorem Boxes.right_integral (h : Boxes u F J) {A B C : Set V}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    {f : V → ℝ} (hf : Integrable f ν) :
    Tendsto (fun i => ∫ t in A ×ˢ (B ×ˢ C), f (right t) ∂(u i).law)
      F (𝓝 (∫ t in A ×ˢ (B ×ˢ C), f (right t) ∂J.law)) := by
  refine test_slot (π := right) (fun L => L.thd) ?_ hf
  intro U hu
  have he : (right ⁻¹' U) ∩ A ×ˢ (B ×ˢ C) = A ×ˢ (B ×ˢ (U ∩ C)) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_prod, right]
    tauto
  rw [he]
  exact h A B _ ha hb (hu.inter hc)

end Pythagorean.Joining

