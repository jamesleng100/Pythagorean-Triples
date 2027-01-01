import Pythagorean.LinePhase
import Pythagorean.Collision
import Pythagorean.Defect

/-!
# A nonconstant transported phase has sparse collisions

On the event that label x goes to label z, multiply by the inverse
twist and pair against the conjugate of the z phase. The product is
one on this event. Relative mixing makes its mean tend to zero.
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Set Joint Relative Sieve Successive Labels
open scoped Topology ComplexConjugate

variable {Y A H : Type} [AddCommGroup A] [Countable A] [a : MeasurableSpace A]
  [MeasurableSingletonClass A] [Group H] {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  [StandardBorelSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {T : Action μ}
  {R : H →* AddAut A} {h : D → Y → H} {F : A → Y → Circle}
  (l : LineLaw T R h F U)

include l in
theorem collision_limit (hs : Cube.Structure) (hc : Family.ClosedFactor T secondFamily U)
    {i j : Position} (hij : i ≠ j) {x : A} (hz : ZeroLine μ U (F x)) (z : A) :
    Tendsto (fun k => (weights k).mean fun p =>
      μ.real {y | R (h (i.quot j p) y) x = z}) five (𝓝 0) := by
  let E (p : Param) := {y | R (h (i.quot j p) y) x = z}
  have he (p) : MeasurableSet[U] (E p) := l.label_meas _ _ (measurableSet_singleton _)
  let c (p : Param) (y : Y) := (l.twist (i.quot j p) x y)⁻¹
  have hm (p) : Measurable[U,circleSpace] (c p) := (l.twist_meas _ _).inv
  let w (p : Param) (y : Y) := (E p).indicator (fun t => (c p t:ℂ)) y
  have hw (p b) : Bounded U (fun y => component b (w p y)) := by
    have heq : (fun y => component b (w p y)) = (E p).indicator (coord b (c p)) := by
      funext y
      by_cases hy : y ∈ E p <;> cases b <;> simp [hy,w,coord,component]
    rw [heq]
    refine ⟨((parts (hm p) b).meas.indicator (he p)),fun y => ?_⟩
    by_cases hy : y ∈ E p
    · rw [indicator_of_mem hy]
      exact (parts (hm p) b).bound y
    simp [indicator_of_notMem hy]
  have ht := scalar_pair hs hc hij (l.entry x) (l.entry z) hz (w := w) hw
  refine ht.congr' (Eventually.of_forall fun k => (weights k).mean_congr fun p _ => ?_)
  have eq : (∫ y, (E p).indicator (fun _ => (1:ℝ)) y ∂μ) = μ.real (E p) := by
    rw [integral_indicator (hc.1 _ (he p)),setIntegral_const,smul_eq_mul,mul_one]
  refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards [l.pull (i.quot j p)] with y hy
  by_cases hx : y ∈ E p
  · have h₁ : R (h (i.quot j p) y) x = z := hx
    have h₂ : c p y * (F x (T.T (i.quot j p) y) * (F z y)⁻¹) = 1 := by
      rw [hy,h₁]
      simp [c,mul_assoc]
    unfold w
    rw [indicator_of_mem hx,indicator_of_mem hx,← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul,← Circle.coe_mul,h₂,Circle.coe_one,Complex.one_re]
  simp [w,indicator_of_notMem hx]

variable {P : Ultrafilter Five}

include l in
theorem sparse (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : Family.ClosedFactor T secondFamily U) (hz : ∀ x, x ≠ 0 → ZeroLine μ U (F x))
    {i j : Position} (hij : i ≠ j) :
    SparseAlong μ R h weights P (i.quot j) :=
  fun x hx z => (collision_limit l hs hc hij (hz x hx) z).mono_left hp

include l in
theorem escape {Λ : Type} [CommGroup Λ] {σ : H →* Λ} {γ : D → Λ} {L : Finset H}
    (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : Family.ClosedFactor T secondFamily U) (hz : ∀ x, x ≠ 0 → ZeroLine μ U (F x))
    (ho : Function.Surjective σ) (hk : SmallKernel σ R)
    (hn : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y))
    (hm : ∀ q r, ∀ᵐ y ∂μ, h (q*r) y = h r y * h q (T.T r y)) :
    Escape σ γ R weights P :=
  ⟨ho,defect_of_near (T := T) hn hm,
    (sparse l hs hp hc hz (show Position.first ≠ .third by decide)).escapes hn hk,
    (sparse l hs hp hc hz (show Position.second ≠ .third by decide)).escapes hn hk,
    (sparse l hs hp hc hz (show Position.first ≠ .second by decide)).escapes hn hk⟩

end Pythagorean.Lines

