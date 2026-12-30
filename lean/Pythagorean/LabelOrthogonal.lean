import Pythagorean.GraphProduct

/-!
# A nonzero graph test forces an arithmetic relation
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter

variable {Y A H G Λ ι : Type} [AddCommGroup A] [Countable A] [a : MeasurableSpace A]
  [MeasurableSingletonClass A] [Group H] [CommGroup G] [b : MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} [IsProbabilityMeasure μ] {T : Action μ} {R : H →* AddAut A}
  {h : D → Y → H} {F : A → Y → G} {obs : G → ℝ}

/-- A real part of a nonconstant phase has zero conditional mean after
    multiplication by any bounded base coefficient and any base phase. -/
def Orthogonal (μ : Measure Y) (F : A → Y → G) (obs : G → ℝ) (U : MeasurableSpace Y) : Prop :=
  letI : MeasurableSpace Y := m
  ∀ z, z ≠ 0 → ∀ (w : Y → ℝ) (c : Y → G), Measurable[U,inferInstance] w →
    (∀ᵐ y ∂μ, |w y| ≤ 1) → Measurable[U,b] c → ∀ E, MeasurableSet[U] E →
    (∫ y in E, w y * obs (c y * F z y) ∂μ) = 0

omit [IsProbabilityMeasure μ] [MeasurableMul₂ G] [MeasurableInv G] in
theorem Orthogonal.varying (ho : Orthogonal μ F obs U) (hu : U ≤ m)
    {d : Y → A} (hd : Measurable[U,a] d) (hn : ∀ᵐ y ∂μ, d y ≠ 0)
    {w : Y → ℝ} {c : Y → G} (hw : Measurable[U,inferInstance] w)
    (hb : ∀ᵐ y ∂μ, |w y| ≤ 1) (hc : Measurable[U,b] c)
    (hi : Integrable (fun y => w y * obs (c y * F (d y) y)) μ) :
    (∫ y, w y * obs (c y * F (d y) y) ∂μ) = 0 := by
  let E := fun z => {y | d y = z}
  have hm (z) : MeasurableSet[U] (E z) := hd (measurableSet_singleton _)
  have he : ⋃ z, E z = univ := by ext; simp [E]
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact disjoint_left.mpr fun _ h₁ h₂ => hij (h₁.symm.trans h₂)
  rw [← setIntegral_univ,← he,integral_iUnion (fun i => hu _ (hm i)) hdisj hi.integrableOn]
  have hz₀ : (∑' _z : A, (0:ℝ)) = 0 := by simp
  refine Eq.trans (tsum_congr ?_) hz₀
  intro z
  by_cases hz : z = 0
  · have hzero : μ (E z) = 0 := by
      subst z
      simpa only [ae_iff,not_not,E] using hn
    rw [Measure.restrict_eq_zero.mpr hzero,integral_zero_measure]
  · refine Eq.trans ?_ (ho z hz w c hw hb hc _ (hm z))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hu _ (hm z))] with y hy
    rw [show d y = z from hy]

variable [CommGroup Λ] {σ : H →* Λ} {γ : D → Λ} {L : Finset H}

omit [IsProbabilityMeasure μ] in
theorem LineLaw.support (l : LineLaw T R h F U) (ho : Orthogonal μ F obs U) (hu : U ≤ m)
    (ht : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y))
    {x z t : A} {p : Param} (hp : p ∉ relation σ γ R L x z t)
    {w : Y → ℝ} {c : Y → G} (hw : Measurable[U,inferInstance] w)
    (hb : ∀ᵐ y ∂μ, |w y| ≤ 1) (hc : Measurable[U,b] c)
    (hi : Integrable (fun y => w y * obs (c y * graphWord T F x z t p y)) μ) :
    (∫ y, w y * obs (c y * graphWord T F x z t p y) ∂μ) = 0 := by
  obtain ⟨hd,c',hc',he⟩ := l.graph x z t p
  have hn : ∀ᵐ y ∂μ, graphLabel R h x z t p y ≠ 0 := by
    filter_upwards [ht (legOne p),ht (legTwo p)] with y h₁ h₂ hz
    exact hp ⟨_,_,h₁,h₂,hz⟩
  have hh : (fun y => w y * obs (c y * graphWord T F x z t p y)) =ᵐ[μ]
      fun y => w y * obs ((c y * c' y) * F (graphLabel R h x z t p y) y) := by
    filter_upwards [he] with y hy
    rw [hy,mul_assoc]
  exact (integral_congr_ae hh).trans (ho.varying hu hd hn hw hb (hc.mul hc') (hi.congr hh))

end Pythagorean.Labels
