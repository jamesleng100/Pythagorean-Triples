import Pythagorean.CrossMatch

/-!
# Integer words in a family of phases and the subgroup of relations
-/

noncomputable section

namespace Pythagorean.Relations

open MeasureTheory Filter Set Cross
open scoped ENNReal

variable {I J X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}


theorem countable_words (I : Type) [Countable I] : Countable (FreeAbelianGroup I) :=
  Countable.of_injective _ (FreeAbelianGroup.equivFinsupp I).injective

def word (f : I → X → Circle) (w : FreeAbelianGroup I) (x : X) : Circle :=
  (FreeAbelianGroup.lift (fun i => Additive.ofMul (f i x)) w).toMul

variable (f : I → X → Circle) (u v : FreeAbelianGroup I)

@[simp] theorem word_zero : word f 0 = 1 := by
  funext x
  rw [word,map_zero]
  rfl

@[simp] theorem word_of (i : I) : word f (FreeAbelianGroup.of i) = f i := by
  funext x
  rw [word,FreeAbelianGroup.lift_apply_of]
  rfl

theorem word_add : word f (u+v) = word f u * word f v := by
  funext x
  rw [word,map_add]
  rfl

theorem word_neg : word f (-u) = (word f u)⁻¹ := by
  funext x
  rw [word,map_neg]
  rfl

theorem word_sub : word f (u-v) = word f u / word f v := by
  rw [sub_eq_add_neg,word_add,word_neg,div_eq_mul_inv]

theorem word_map (b : J → I) (w : FreeAbelianGroup J) :
    word f (FreeAbelianGroup.map b w) = word (f ∘ b) w := by
  induction w using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero,word_zero,word_zero]
  | of i => rw [FreeAbelianGroup.map_of_apply,word_of,word_of]; rfl
  | neg i ih => rw [map_neg,word_neg,word_neg,ih]
  | add _ _ ih ih' => rw [map_add,word_add,word_add,ih,ih']

theorem word_meas (hf : ∀ i, Measurable (f i)) : Measurable (word f u) := by
  induction u using FreeAbelianGroup.induction_on with
  | zero => rw [word_zero]; exact measurable_one
  | of i => rw [word_of]; exact hf i
  | neg i ih => rw [word_neg]; exact ih.inv
  | add _ _ ih ih' => rw [word_add]; exact ih.mul ih'

def kernel (μ : Measure X) (f : I → X → Circle) : AddSubgroup (FreeAbelianGroup I) where
  carrier := {w | Flat μ (word f w)}
  zero_mem' := by
    change Flat μ (word f 0)
    rw [word_zero]
    exact ⟨1,Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨z,hz⟩ ⟨t,ht⟩
    refine ⟨z*t,?_⟩
    filter_upwards [hz,ht] with x hx hy
    rw [word_add,Pi.mul_apply,hx,hy]
  neg_mem' := by
    rintro a ⟨z,hz⟩
    refine ⟨z⁻¹,?_⟩
    filter_upwards [hz] with x hx
    rw [word_neg,Pi.inv_apply,hx]

def Same (μ : Measure X) (ν : Measure Y) (f : I → X → Circle) (g : I → Y → Circle) :=
  ∀ w, Flat μ (word f w) ↔ Flat ν (word g w)

variable {f} {g : I → Y → Circle}

theorem Same.kernel_eq (h : Same μ ν f g) : kernel μ f = kernel ν g :=
  SetLike.ext fun w => h w

theorem Same.reindex (h : Same μ ν f g) (b : J → I) : Same μ ν (f ∘ b) (g ∘ b) := by
  intro w
  rw [← word_map,← word_map]
  exact h _

end Pythagorean.Relations

