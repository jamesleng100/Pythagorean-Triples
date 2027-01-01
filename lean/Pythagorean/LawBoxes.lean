import Pythagorean.LawPosition
import Pythagorean.Relative

/-!
# The coordinatewise base on a triple joining

The event tests use one unrestricted coordinate in addition to the
entire base. Two applications of the pi-system lemma suffice.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter MeasurableSpace Set Relative

variable {X ι : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} {T : Action μ} {u : ι → Weights} {F : Filter ι} {J : Joining μ}

theorem Centered.of_pi {D : Set (Set X)} (hd : IsPiSystem D) (hm : generateFrom D ≤ m)
    (hD : univ ∈ D) {f : X → ℝ} (hf : Integrable f μ)
    (ht : ∀ E ∈ D, (∫ x in E, f x ∂μ) = 0) :
    Centered μ (generateFrom D) f := by
  have hz : (∫ x, f x ∂μ) = 0 := by simpa only [setIntegral_univ] using ht _ hD
  refine MeasurableSpace.induction_on_inter
    (m := generateFrom D) (C := fun E _ => (∫ x in E, f x ∂μ) = 0)
    rfl hd setIntegral_empty ht ?_ ?_
  · intro E he ih
    rw [setIntegral_compl (hm E he) hf,hz,ih,sub_self]
  · intro s hd hs ih
    rw [integral_iUnion (fun i => hm _ (hs i)) hd hf.integrableOn]
    simp only [ih,tsum_zero]

namespace Joint

def baseBoxes (U : MeasurableSpace X) : Set (Set (Three X)) :=
  {E | ∃ A B C, MeasurableSet[U] A ∧ MeasurableSet[U] B ∧ MeasurableSet[U] C ∧
    E = A ×ˢ (B ×ˢ C)}

abbrev boxSpace (U : MeasurableSpace X) := generateFrom (baseBoxes U)

theorem baseBoxes_pi (U : MeasurableSpace X) : IsPiSystem (baseBoxes U) := by
  rintro _ ⟨A,B,C,ha,hb,hc,rfl⟩ _ ⟨L,M,N,hl,hm,hn,rfl⟩ _
  refine ⟨_,_,_,ha.inter hl,hb.inter hm,hc.inter hn,?_⟩
  ext t
  simp only [mem_prod,mem_inter_iff]
  tauto

theorem univ_mem_boxes (U : MeasurableSpace X) : univ ∈ baseBoxes U :=
  ⟨univ,univ,univ,.univ,.univ,.univ,by simp⟩

theorem box_le (hu : U ≤ m) : boxSpace U ≤ (inferInstance : MeasurableSpace (Three X)) := by
  apply generateFrom_le
  rintro _ ⟨A,B,C,ha,hb,hc,rfl⟩
  exact (hu _ ha).prod ((hu _ hb).prod (hu _ hc))

theorem view_boxes (U : MeasurableSpace X) (i : Position) :
    Measurable[boxSpace U,U] (i.view (X := X)) := by
  intro E he
  apply measurableSet_generateFrom
  cases i
  · refine ⟨E,univ,univ,he,.univ,.univ,?_⟩
    ext t
    simp [Position.view,left]
  · refine ⟨univ,E,univ,.univ,he,.univ,?_⟩
    ext t
    simp [Position.view,mid]
  · refine ⟨univ,univ,E,.univ,.univ,he,?_⟩
    ext t
    simp [Position.view,right]

theorem box_invariant [F.NeBot] (h : WeightedLimit T u F J) (hi : T.Invariant U) :
    h.action.Invariant (boxSpace U) := by
  intro q
  have hm : Measurable[boxSpace U,boxSpace U] (h.action.T q) := by
    apply Measurable.of_le_map
    apply generateFrom_le
    rintro _ ⟨A,B,C,ha,hb,hc,rfl⟩
    change MeasurableSet[boxSpace U] (h.action.T q ⁻¹' (A ×ˢ (B ×ˢ C)))
    exact measurableSet_generateFrom ⟨_,_,_,hi q _ ha,hi q _ hb,hi q _ hc,rfl⟩
  exact fun _ he => hm he

theorem centered_boxes (hu : U ≤ m) (j : Position) {f : Three X → ℝ}
    (hf : Integrable f J.law)
    (ht : ∀ A B C E : Set X, MeasurableSet[U] A → MeasurableSet[U] B →
      MeasurableSet[U] C → MeasurableSet E →
        (∫ x in j.view ⁻¹' E ∩ (A ×ˢ (B ×ˢ C)), f x ∂J.law) = 0) :
    Centered J.law (joint (boxSpace U) m j.view) f := by
  have hj := (j.marginal J).measurable
  refine Centered.of_pi (Relative.pi _ _ _) (joint_le (box_le hu) le_rfl hj)
    ⟨univ,univ,.univ,.univ,by simp⟩ hf ?_
  rintro _ ⟨D,E,hd,he,rfl⟩
  rw [← setIntegral_indicator (hj he)]
  refine Centered.of_pi (baseBoxes_pi U) (box_le hu) (univ_mem_boxes U)
    (hf.indicator (hj he)) ?_ D hd
  rintro _ ⟨A,B,C,ha,hb,hc,rfl⟩
  rw [setIntegral_indicator (hj he),inter_comm]
  exact ht _ _ _ _ ha hb hc he

end Joint
end Pythagorean

