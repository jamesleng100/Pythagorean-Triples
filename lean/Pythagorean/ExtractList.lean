import Pythagorean.Induced
import Pythagorean.Synchronize

/-!
# A finite family of transported lines gives a square list

The distinguished label is represented by one fixed coordinate
everywhere, including the exceptional fibres. The transport law itself
is an almost-everywhere statement.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Transport
open Pythagorean.Ordering

variable {Y E G : Type} [CommGroup G] [b : MeasurableSpace G]

/-- One list, with the permutation action defined at all rational times. -/
structure PhaseList (U : MeasurableSpace Y) [m : MeasurableSpace Y] {μ : Measure Y}
    (T : Action μ) (G : Type) [CommGroup G] [MeasurableSpace G] where
  size : ℕ
  φ : Y → Tuple size G
  τ : D → Y → Equiv.Perm (Fin size)
  c : ℕ → Y → Tuple size G
  measurable : Measurable φ
  index : ∀ q, Measurable[U,inferInstance] (τ q)
  square : SquareList T φ (fun n => τ (posNat n)) c U
  one : ∀ᵐ y ∂μ, τ 1 y = 1
  mul : ∀ q r, ∀ᵐ y ∂μ, τ (q*r) y = τ q (T.T r y) * τ r y

namespace Labels

variable {U : MeasurableSpace Y} [m : MeasurableSpace Y] [MeasurableSpace E]
  [Countable E] [MeasurableSingletonClass E] {μ : Measure Y} [IsProbabilityMeasure μ]
  {T : Action μ} {a : D → Y → Equiv.Perm E} {I : Y → Finset E}

theorem Family.extract (h : Family T a I U) (hu : U ≤ m) (hi : T.Invariant U)
    (he : Invariant.JointlyErgodic T.T μ) {v : E} (hv : ∀ᵐ y ∂μ, v ∈ I y)
    {F : E → Y → G} {c : ℕ → E → Y → G}
    (hf : ∀ z, Measurable (F z)) (hc : ∀ n z, Measurable[U,b] (c n z))
    (hlaw : ∀ n : ℕ, 0 < n → ∀ᵐ y ∂μ, ∀ z ∈ I y,
      F (a (posNat n) y z) (T.T (posNat n) y) = c n z y * F z y ^ (n^2)) :
    ∃ (L : PhaseList U T G) (j : Fin L.size), ∀ y, L.φ y j = F v y := by
  obtain ⟨s,j,e,τ,hei,hej⟩ := h.index hu hi he hv
  let φ : Y → Tuple s G := fun y i => F (e y i) y
  let d : ℕ → Y → Tuple s G := fun n y i => c n (e y i) y
  have hφ : Measurable φ := by
    apply measurable_pi_lambda
    intro i
    exact measurable_lookup (f := F)
      ((measurable_pi_apply i).comp (hei.labels.mono hu le_rfl)) hf
  have hτ (q) : Measurable[U,inferInstance] (fun y i => τ q y i) :=
    (measurable_of_countable (fun p : Equiv.Perm (Fin s) => fun i => p i)).comp (hei.permutations q)
  have hd (n) : Measurable[U,inferInstance] (d n) := by
    have hme := hei.labels
    let _ : MeasurableSpace Y := U
    apply measurable_pi_lambda
    intro i
    exact measurable_lookup (f := c n) ((measurable_pi_apply i).comp hme) (hc n)
  have hs : SquareList T φ (fun n => τ (posNat n)) d U := by
    refine ⟨fun n => hτ _,hd,?_⟩
    intro n hn
    filter_upwards [hei.covers,hei.moves (posNat n),hlaw n hn] with y hy hmove hline i
    change F (e (T.T (posNat n) y) (τ (posNat n) y i)) (T.T (posNat n) y) = _
    rw [hmove]
    exact hline _ ((hy.2 _).mpr ⟨i,rfl⟩)
  refine ⟨⟨s,φ,τ,d,hφ,hei.permutations,hs,hei.one h.transport,hei.mul h.transport⟩,j,?_⟩
  intro y
  change F (e y j) y = F v y
  rw [hej]

end Labels

end Pythagorean
