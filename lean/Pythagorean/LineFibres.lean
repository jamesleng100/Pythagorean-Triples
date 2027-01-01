import Pythagorean.LineTesting

/-!
# Decomposition on the fibres of the transported label

There is no fixed finite bound on the number of pieces needed in this
argument. Each piece is a single test and the pieces form a measurable
partition indexed by the countable label group.
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Set Labels
open scoped InnerProductSpace ComplexConjugate Topology

variable {Y A H : Type} [AddCommGroup A] [Countable A] [a : MeasurableSpace A]
  [MeasurableSingletonClass A] [Group H] {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} [IsProbabilityMeasure μ] {T : Action μ}
  {R : H →* AddAut A} {h : D → Y → H} {F : A → Y → Circle}
  (l : LineLaw T R h F U)

theorem zero_base : ∀ᵐ y ∂μ, F 0 y = (l.prod 0 0 y)⁻¹ := by
  filter_upwards [l.add] with y hy
  have hh := hy 0 0
  rw [zero_add,← mul_assoc] at hh
  have hh' : l.prod 0 0 y * F 0 y = 1 :=
    mul_right_cancel (hh.symm.trans (one_mul _).symm)
  calc
    F 0 y = (l.prod 0 0 y)⁻¹ * (l.prod 0 0 y * F 0 y) := (inv_mul_cancel_left _ _).symm
    _ = _ := by rw [hh',mul_one]

include l in
theorem cut_test (hu : U ≤ m) {x z : A} {p : Param} {w : Y → ℂ} (hw : Disk U w)
    {b : Lp ℂ 2 μ} (hb : ⇑b =ᵐ[μ] fun y => w y * product T F x z p y) (i : A) :
    ∃ v ∈ tests μ U F, ⇑v =ᵐ[μ] {y | graphLabel R h x z 0 p y = i}.indicator (⇑b) := by
  let E := {y | graphLabel R h x z 0 p y = i}
  have he : MeasurableSet[U] E := (l.graph x z 0 p).1 (measurableSet_singleton _)
  obtain ⟨_,c,hc,ha⟩ := l.graph x z (-i) p
  let d (y : Y) := c y * (l.prod 0 0 y)⁻¹
  let u := E.indicator fun y => conj (w y * (d y:ℂ))
  have hu' : Disk U u := by
    have hd : Measurable[U,circleSpace] d := hc.mul (l.prod_meas 0 0).inv
    letI : MeasurableSpace Y := U
    exact (hw.mul (disk_circle hd)).star.cut he
  obtain ⟨v,hv,_⟩ := (((hu'.mono hu).mul (disk_circle (l.entry (-i)))).star).rep (μ := μ)
  refine ⟨v,⟨-i,u,hu',hv⟩,?_⟩
  filter_upwards [hb,hv,ha,zero_base l] with y h₁ h₂ h₃ h₄
  change v y = E.indicator (⇑b) y
  by_cases hy : y ∈ E
  · have hsum : graphLabel R h x z (-i) p y = 0 := by
      change graphLabel R h x z 0 p y = i at hy
      simp only [graphLabel,add_zero] at hy
      rw [graphLabel,hy,add_neg_cancel]
    have hd : d y = graphWord T F x z (-i) p y := by rw [h₃,hsum,h₄]
    rw [h₂,indicator_of_mem hy,h₁]
    have hmul : d y * (F (-i) y)⁻¹ =
        F x (T.T (legOne p) y) * F z (T.T (legTwo p) y) := by
      rw [hd,graphWord,mul_inv_cancel_right]
    unfold u
    rw [indicator_of_mem hy,map_mul,starRingEnd_self_apply,mul_assoc,← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul,hmul,Circle.coe_mul,product]
  simp [h₂,u,indicator_of_notMem hy]

include l in
theorem perpendicular (hu : U ≤ m) {x z : A} {p : Param} {w : Y → ℂ} (hw : Disk U w)
    {b : Lp ℂ 2 μ} (hb : ⇑b =ᵐ[μ] fun y => w y * product T F x z p y)
    (v : Lp ℂ 2 μ) (hv : ∀ r ∈ tests μ U F, ⟪r,v⟫_ℝ = 0) : ⟪b,v⟫_ℝ = 0 := by
  rw [L2.inner_def]
  apply fibre_zero hu (l.graph x z 0 p).1 (L2.integrable_inner (𝕜 := ℝ) b v)
  intro i
  obtain ⟨r,hr,he⟩ := cut_test l hu hw hb i
  have hz := hv r hr
  rw [L2.inner_def] at hz
  let E := {y | graphLabel R h x z 0 p y = i}
  have hE : MeasurableSet E := hu _ ((l.graph x z 0 p).1 (measurableSet_singleton _))
  rw [← integral_indicator hE]
  refine Eq.trans ?_ hz
  apply integral_congr_ae
  filter_upwards [he] with y hy
  by_cases hy' : y ∈ E
  · rw [hy,indicator_of_mem hy',indicator_of_mem hy']
  rw [hy,indicator_of_notMem hy',indicator_of_notMem hy',inner_zero_left]

end Pythagorean.Lines

