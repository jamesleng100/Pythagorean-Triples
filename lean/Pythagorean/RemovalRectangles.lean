import Pythagorean.RemovalProjection
import Pythagorean.RemovalDrop

/-!
# Adding an algebra of tests to an intermediate factor
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory MeasurableSpace

variable {Ω : Type} {W A L : MeasurableSpace Ω} {H : Set (Set Ω)}

def bands (W : MeasurableSpace Ω) (H : Set (Set Ω)) :=
  {B : Set Ω | ∃ U ∈ H, ∃ D, MeasurableSet[W] D ∧ B = U ∩ D}

theorem bands_generate (W : MeasurableSpace Ω) (hh : IsSetAlgebra H) :
    W ⊔ generateFrom H = generateFrom (bands W H) := by
  refine le_antisymm (sup_le ?_ (generateFrom_le ?_)) (generateFrom_le ?_)
  · intro D hd
    exact measurableSet_generateFrom ⟨univ,hh.univ_mem,D,hd,(univ_inter _).symm⟩
  · intro U hu
    exact measurableSet_generateFrom ⟨U,hu,univ,MeasurableSet.univ,(inter_univ _).symm⟩
  rintro _ ⟨U,hu,D,hd,rfl⟩
  exact ((show generateFrom H ≤ W ⊔ generateFrom H from le_sup_right) _
    (measurableSet_generateFrom hu)).inter ((show W ≤ W ⊔ generateFrom H from le_sup_left) _ hd)

theorem bands_pi (W : MeasurableSpace Ω) (hh : IsSetAlgebra H) : IsPiSystem (bands W H) := by
  rintro _ ⟨U,hu,D,hd,rfl⟩ _ ⟨V,hv,E,he,rfl⟩ _
  refine ⟨_,hh.inter_mem hu hv,_,hd.inter he,?_⟩
  ext x
  simp only [mem_inter_iff]
  tauto

variable [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem bands_projects (hh : IsSetAlgebra H) (hm : generateFrom H ≤ m)
    (hl : L ≤ W) (hw : W ≤ A) (ha : A ≤ m)
    (h : ∀ U ∈ H, ∀ V, MeasurableSet[A] V →
      (∫ x in V, chance μ L U x ∂μ) = μ.real (U ∩ V)) :
    Projects μ (W ⊔ generateFrom H) W A := by
  have hw' := hw.trans ha
  have hu := sup_le hw' hm
  intro T V ht hv
  rw [chance_symm μ hw' (hu _ ht) (ha _ hv),inter_comm]
  refine extend_integral hu (bands_generate W hh) (bands_pi W hh)
    ⟨univ,hh.univ_mem,univ,MeasurableSet.univ,(inter_univ _).symm⟩
    (ha _ hv) integrable_condExp ?_ ht
  rintro _ ⟨U,hu',D,hd,rfl⟩
  have hu'' := hm _ (measurableSet_generateFrom hu')
  have he := chance_unique (μ := μ) hw' hl hu'' (fun B hb => h U hu' B (hw _ hb))
  have hp : chance μ W (U ∩ D) =ᵐ[μ] D.indicator (chance μ L U) := by
    have hi : event (U ∩ D) = D.indicator (event U) := by
      ext x
      unfold event
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx]
        by_cases hy : x ∈ U
        · rw [indicator_of_mem (show x ∈ U ∩ D from ⟨hy,hx⟩),indicator_of_mem hy]
        rw [indicator_of_notMem (show x ∉ U ∩ D from fun h => hy h.1),indicator_of_notMem hy]
      rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ U ∩ D from fun h => hx h.2)]
    unfold chance
    rw [hi]
    refine (condExp_indicator (event_integrable hu'') hd).trans ?_
    filter_upwards [he] with x hx
    by_cases hx' : x ∈ D
    · rw [indicator_of_mem hx',indicator_of_mem hx']
      exact hx.symm
    rw [indicator_of_notMem hx',indicator_of_notMem hx']
  rw [chance_symm μ hw' (ha _ hv) (hu''.inter (hw' _ hd)),
    integral_congr_ae (ae_restrict_of_ae hp),setIntegral_indicator (hw' _ hd),
    h U hu' _ (hv.inter (hw _ hd)),← inter_assoc,inter_comm U V,inter_assoc]

end Pythagorean.Removal

