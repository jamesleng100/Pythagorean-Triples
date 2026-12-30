import Pythagorean.ExtractList
import Pythagorean.Inverse

/-!
# Combining countably many visible phases

A distinguished entry of each finite list suffices for generation. The
other entries are retained in full when passing to the ordered copy.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Transport MeasurableSpace
open Pythagorean.Ordering

variable {Y G : Type} {U Z : MeasurableSpace Y} [m : MeasurableSpace Y] {μ : Measure Y}
  {T : Action μ} [CommGroup G] [b : MeasurableSpace G]

def Visible (T : Action μ) (f : Y → G) (U : MeasurableSpace Y) : Prop :=
  letI : MeasurableSpace Y := m
  ∃ (L : PhaseList U T G) (j : Fin L.size), ∀ y, L.φ y j = f y

abbrev phaseFactor (U : MeasurableSpace Y) (F : ℕ → Y → G) : MeasurableSpace Y :=
  U ⊔ (inferInstance : MeasurableSpace (ℕ → G)).comap (fun y i => F i y)

namespace PhaseList

variable (L : ℕ → PhaseList U T G)

abbrev sizes : ℕ → ℕ := fun i => (L i).size

def cocycle (q : D) (y : Y) : Orders (sizes L) := fun i => (L i).τ q y

theorem measurable_cocycle (hu : U ≤ m) (q) : Measurable (cocycle L q) :=
  measurable_pi_lambda _ fun i => ((L i).index q).mono hu le_rfl

theorem one_cocycle : ∀ᵐ y ∂μ, cocycle L 1 y = 1 := by
  filter_upwards [ae_all_iff.mpr fun i => (L i).one] with y hy
  exact funext hy

theorem mul_cocycle (q r : D) :
    ∀ᵐ y ∂μ, cocycle L (q*r) y = cocycle L q (T.T r y) * cocycle L r y := by
  filter_upwards [ae_all_iff.mpr fun i => (L i).mul q r] with y hy
  exact funext hy

theorem generates {F : ℕ → Y → G} (j : ∀ i, Fin ((L i).size))
    (he : ∀ i y, (L i).φ y (j i) = F i y) :
    phaseFactor U F ≤ U ⊔ (inferInstance : MeasurableSpace (Tuples (sizes L) G)).comap
      (fun y i => (L i).φ y) := by
  let f : Y → Tuples (sizes L) G := fun y i => (L i).φ y
  let g : Tuples (sizes L) G → (ℕ → G) := fun t i => t i (j i)
  have hg : Measurable g := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (j i)).comp (measurable_pi_apply i)
  have eq : (fun y i => F i y) = g ∘ f := funext fun y => funext fun i => (he i y).symm
  unfold phaseFactor
  rw [eq,← comap_comp]
  exact sup_le_sup_left (comap_mono hg.comap_le) _

end PhaseList

theorem Visible.measurable {f : Y → G} (h : Visible T f U) : Measurable f := by
  obtain ⟨L,j,he⟩ := h
  rw [← funext he]
  exact (measurable_pi_apply j).comp L.measurable

omit [CommGroup G] in
theorem phaseFactor_le {F : ℕ → Y → G} (hu : U ≤ m) (hf : ∀ i, Measurable (F i)) :
    phaseFactor U F ≤ m :=
  sup_le hu (measurable_pi_lambda _ hf).comap_le

end Pythagorean
