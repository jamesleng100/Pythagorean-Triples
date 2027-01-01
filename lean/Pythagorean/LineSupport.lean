import Pythagorean.LineVectors
import Pythagorean.Detection
import Pythagorean.GraphProduct

/-!
# Support of a complex phase correlation on arithmetic relations
-/

noncomputable section

namespace Pythagorean.Lines

open MeasureTheory Filter Set Labels

variable {Y : Type} {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} [IsProbabilityMeasure μ]

theorem ZeroLine.integral {φ : Y → Circle} (hz : ZeroLine μ U φ) (hu : U ≤ m)
    (hφ : Measurable φ) {w : Y → ℂ} (hw : Disk U w) :
    (∫ y, (w y * (φ y:ℂ)).re ∂μ) = 0 := by
  have hp := disk_circle hφ
  have hr := ((hw.mono hu).re.mul hp.re).integrable (μ := μ)
  have hi := ((hw.mono hu).im.mul hp.im).integrable (μ := μ)
  have h₁ : (∫ y, (w y).re * (φ y:ℂ).re ∂μ) = 0 :=
    (hz false).annihilates hu hp.re.integrable (Disk.re (m := U) hw).meas hr
  have h₂ : (∫ y, (w y).im * (φ y:ℂ).im ∂μ) = 0 :=
    (hz true).annihilates hu hp.im.integrable (Disk.im (m := U) hw).meas hi
  simp only [Complex.mul_re]
  rw [integral_sub hr hi,h₁,h₂,sub_zero]

variable {A H Λ : Type} [AddCommGroup A] [Countable A] [a : MeasurableSpace A]
  [MeasurableSingletonClass A] [Group H] [CommGroup Λ] {σ : H →* Λ} {γ : D → Λ}
  {L : Finset H} {T : Action μ} {R : H →* AddAut A} {h : D → Y → H}
  {F : A → Y → Circle} (l : LineLaw T R h F U)

include l in
theorem support (hu : U ≤ m) (hz : ∀ x, x ≠ 0 → ZeroLine μ U (F x))
    (hn : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y))
    {x z t : A} {p : Param} (hp : p ∉ relation σ γ R L x z t)
    {w : Y → ℂ} (hw : Disk U w) :
    (∫ y, (w y * (graphWord (G := Circle) T F x z t p y:ℂ)).re ∂μ) = 0 := by
  obtain ⟨hd,c,hc,he⟩ := l.graph x z t p
  let d := graphLabel R h x z t p
  have hn' : ∀ᵐ y ∂μ, d y ≠ 0 := by
    filter_upwards [hn (legOne p),hn (legTwo p)] with y h₁ h₂ hh
    exact hp ⟨_,_,h₁,h₂,hh⟩
  have hm : Measurable (graphWord T F x z t p) :=
    (((l.entry x).comp (T.preserves _).measurable).mul
      ((l.entry z).comp (T.preserves _).measurable)).mul (l.entry t)
  apply fibre_zero hu hd (((hw.mono hu).mul (disk_circle hm)).re.integrable)
  intro i
  let E := {y | d y = i}
  have hE : MeasurableSet[U] E := hd (measurableSet_singleton _)
  by_cases hi : i = 0
  · have hm' : μ E = 0 := by simpa only [ae_iff,not_not,E,hi] using hn'
    rw [Measure.restrict_eq_zero.mpr hm',integral_zero_measure]
  have hw' : Disk U (E.indicator fun y => w y * (c y:ℂ)) := by
    letI : MeasurableSpace Y := U
    exact (hw.mul (disk_circle hc)).cut hE
  rw [← integral_indicator (hu _ hE)]
  refine Eq.trans ?_ ((hz i hi).integral hu (l.entry i) hw')
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases hy' : y ∈ E
  · have hh : graphLabel R h x z t p y = i := hy'
    rw [indicator_of_mem hy',indicator_of_mem hy',hy,hh,Circle.coe_mul,mul_assoc]
  simp [indicator_of_notMem hy']

end Pythagorean.Lines

