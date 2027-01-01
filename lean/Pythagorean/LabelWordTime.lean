import Pythagorean.LabelRelations

/-!
# Integer relations under pullback and multiplication by constants
-/

noncomputable section

namespace Pythagorean.Relations

open MeasureTheory Filter Set Cross
open scoped ENNReal

variable {I J X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}


open Components

variable {Z : Type} [MeasurableSpace Z] {κ : Measure Z}
  {f : I → X → Circle} {g : I → Y → Circle} {h : I → Z → Circle}

theorem Same.refl (μ : Measure X) (f : I → X → Circle) : Same μ μ f f := fun _ => Iff.rfl

theorem Same.symm (hf : Same μ ν f g) : Same ν μ g f := fun w => (hf w).symm

theorem Same.trans (hf : Same μ ν f g) (hg : Same ν κ g h) : Same μ κ f h :=
  fun w => (hf w).trans (hg w)

theorem Pure.reindex (hf : Pure μ f) (b : J → I) : Pure μ (f ∘ b) := by
  intro w
  rw [← word_map]
  exact hf _

def Carries (μ : Measure X) (π : X → Y) (f : I → X → Circle) (g : I → Y → Circle) :=
  ∀ i, ∃ z : Circle, ∀ᵐ x ∂μ, g i (π x) = z * f i x

variable {π : X → Y}

theorem Carries.word_move (h : Carries μ π f g) (w : FreeAbelianGroup I) :
    ∃ z : Circle, ∀ᵐ x ∂μ, word g w (π x) = z * word f w x := by
  induction w using FreeAbelianGroup.induction_on with
  | zero => exact ⟨1,Eventually.of_forall fun x => by simp⟩
  | of i => rw [word_of,word_of]; exact h _
  | neg i ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z⁻¹,?_⟩
    filter_upwards [hz] with x hx
    rw [word_neg,word_neg,Pi.inv_apply,Pi.inv_apply,hx,mul_inv]
  | add _ _ ih ih' =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨t,ht⟩ := ih'
    refine ⟨z*t,?_⟩
    filter_upwards [hz,ht] with x hx hy
    rw [word_add,word_add,Pi.mul_apply,Pi.mul_apply,hx,hy]
    ac_rfl

theorem Carries.same [IsProbabilityMeasure μ] [StandardBorelSpace X] [StandardBorelSpace Y]
    (h : Carries μ π f g) (hp : MeasurePreserving π μ ν) : Same μ ν f g := by
  intro w
  obtain ⟨z,hz⟩ := h.word_move w
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨z*r,transfer_ae hp ?_⟩
    filter_upwards [hz,hr] with x hx hx'
    rw [hx,hx']
  rintro ⟨r,hr⟩
  refine ⟨z⁻¹*r,?_⟩
  filter_upwards [hz,hp.quasiMeasurePreserving.ae hr] with x hx hx'
  rw [← hx',hx,inv_mul_cancel_left]

end Pythagorean.Relations

