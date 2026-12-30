import Pythagorean.LabelOrthogonal
import Pythagorean.Relations

/-!
# A surviving graph mode in the representation forces a visible label
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter
open scoped Topology

variable {Y A H G Λ ι : Type} [AddCommGroup A] [Countable A] [a : MeasurableSpace A]
  [MeasurableSingletonClass A] [Group H] [CommGroup G] [b : MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} [IsProbabilityMeasure μ] {T : Action μ} {R : H →* AddAut A}
  {h : D → Y → H} {F : A → Y → G} {obs : G → ℝ}
  [CommGroup Λ] {σ : H →* Λ} {γ : D → Λ} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι}

def GraphSignal (T : Action μ) (u : ι → Weights) (P : Ultrafilter ι) (F : A → Y → G)
    (x z t : A) (U : MeasurableSpace Y) : Prop :=
  letI : MeasurableSpace Y := m
  ∃ (obs : G → ℝ) (w : Param → Y → ℝ) (c : Param → Y → G),
    Orthogonal μ F obs U ∧ (∀ g, |obs g| ≤ 1) ∧
    (∀ p, Measurable[U,inferInstance] (w p)) ∧ (∀ p, ∀ᵐ y ∂μ, |w p y| ≤ 1) ∧
    (∀ p, Measurable[U,b] (c p)) ∧
    (∀ p, Integrable (fun y => w p y * obs (c p y * graphWord T F x z t p y)) μ) ∧
    ¬ Tendsto (fun i => (u i).mean fun p =>
      ∫ y, w p y * obs (c p y * graphWord T F x z t p y) ∂μ) (P : Filter ι) (𝓝 0)

theorem GraphSignal.not_rare {x z t : A} (hs : GraphSignal T u P F x z t U)
    (l : LineLaw T R h F U) (hu : U ≤ m) (ht : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y)) :
    ¬ Rare u P (relation σ γ R L x z t) := by
  obtain ⟨obs,w,c,ho,ho',hw,hb,hc,hi,hn⟩ := hs
  intro hr
  refine hn (hr.vanishes (C := 1) ?_ ?_)
  · intro p
    let f := fun y => w p y * obs (c p y * graphWord T F x z t p y)
    have hh : ∀ᵐ y ∂μ, ‖f y‖ ≤ 1 := by
      filter_upwards [hb p] with y hy
      rw [Real.norm_eq_abs]
      unfold f
      rw [abs_mul]
      exact mul_le_one₀ hy (abs_nonneg _) (ho' _)
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hi p).norm (integrable_const _) hh).trans_eq
        (by rw [integral_const,probReal_univ,one_smul]))
  · intro p hp
    exact l.support ho hu ht hp (hw p) (hb p) (hc p) (hi p)

theorem GraphSignal.visible {x z t : A} (hs : GraphSignal T u P F x z t U)
    (hk : KernelInput σ γ R u P) (ht : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y))
    (hu : U ≤ m) (hinv : T.Invariant U) (he : Invariant.JointlyErgodic T.T μ)
    (h1 : ∀ᵐ y ∂μ, h 1 y = 1)
    (hmul : ∀ q r, ∀ᵐ y ∂μ, h (q*r) y = h r y * h q (T.T r y))
    (l : LineLaw T R h F U) : Visible T (F z) U :=
  hk.visible ht hu hinv he h1 hmul l (hs.not_rare l hu ht)

end Pythagorean.Labels
