import Pythagorean.LineSupport
import Pythagorean.Rare

/-!
# Testing a pair of transported phases against fixed lines
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Set Labels
open scoped InnerProductSpace ComplexConjugate Topology

variable {Y A H Λ ι : Type} [AddCommGroup A] [Countable A] [a : MeasurableSpace A]
  [MeasurableSingletonClass A] [Group H] [CommGroup Λ] {σ : H →* Λ} {γ : D → Λ}
  {L : Finset H} {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} [IsProbabilityMeasure μ] {T : Action μ}
  {R : H →* AddAut A} {h : D → Y → H} {F : A → Y → Circle}

def product (T : Action μ) (F : A → Y → Circle) (x z : A) (p : Param) (y : Y) : ℂ :=
  (F x (T.T (legOne p) y) : ℂ) * (F z (T.T (legTwo p) y) : ℂ)

def tests (μ : Measure Y) (U : MeasurableSpace Y) (F : A → Y → Circle) :
    Set (Lp ℂ 2 μ) :=
  letI : MeasurableSpace Y := m
  {v | ∃ t : A, ∃ w : Y → ℂ, Disk U w ∧ ⇑v =ᵐ[μ] fun y => conj (w y * (F t y:ℂ))}

theorem test_inner {v b : Lp ℂ 2 μ} {w w' : Y → ℂ} {x z t : A} {p : Param}
    (hv : ⇑v =ᵐ[μ] fun y => conj (w' y * (F t y:ℂ)))
    (hb : ⇑b =ᵐ[μ] fun y => w y * product T F x z p y) :
    ⟪v,b⟫_ℝ = ∫ y, ((w y * w' y) * (graphWord (G := Circle) T F x z t p y:ℂ)).re ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv,hb] with y h₁ h₂
  change (b y * conj (v y)).re = _
  rw [h₁,h₂,starRingEnd_self_apply,graphWord,Circle.coe_mul,Circle.coe_mul,product]
  congr 1
  ring

variable (l : LineLaw T R h F U) {u : ι → Weights} {P : Filter ι}
  {x z : A} {w : Param → Y → ℂ} {b : Param → Lp ℂ 2 μ}

include l in
theorem pair_null_on_tests (hu : U ≤ m) (hz : ∀ t, t ≠ 0 → ZeroLine μ U (F t))
    (hn : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y))
    (hr : ∀ t, Rare u P (relation σ γ R L x z t))
    (hw : ∀ p, Disk U (w p))
    (hb : ∀ p, ⇑(b p) =ᵐ[μ] fun y => w p y * product T F x z p y)
    (hb' : ∀ p, ‖b p‖ ≤ 1) (v : Lp ℂ 2 μ) (hv : v ∈ tests μ U F) :
    Tendsto (fun i => (u i).mean fun p => ⟪v,b p⟫_ℝ) P (𝓝 0) := by
  obtain ⟨t,w',hw',hv⟩ := hv
  apply (hr t).vanishes (C := ‖v‖)
  · exact fun p => (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hb' p))
  intro p hp
  rw [test_inner hv (hb p)]
  exact support l hu hz hn hp (by
    letI : MeasurableSpace Y := U
    exact (hw p).mul hw')

end Pythagorean.Lines

