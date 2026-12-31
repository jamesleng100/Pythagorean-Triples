import Pythagorean.SeparateCharacters
import Pythagorean.HaarOrder
import Pythagorean.Action

/-!
# The compact group of all characters of the discrete positive rationals

No regularity in the rational argument is imposed.
-/

noncomputable section

namespace Pythagorean.Spectrum

open Set MeasureTheory TopologicalSpace

def frequencies : Subgroup (D → Circle) where
  carrier := {f | ∀ q r, f (q*r) = f q * f r}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg q r
    simp only [Pi.mul_apply,show f (q*r) = _ from hf q r,show g (q*r) = _ from hg q r]
    ac_rfl
  inv_mem' := by
    intro f hf q r
    simp only [Pi.inv_apply,show f (q*r) = _ from hf q r,mul_inv_rev,mul_comm]

abbrev Ω := ↥frequencies

theorem closed : IsClosed (frequencies : Set (D → Circle)) := by
  have h : (frequencies : Set (D → Circle)) =
      ⋂ q : D, ⋂ r : D, {f | f (q*r) = f q * f r} := by
    ext f
    simp [frequencies]
  rw [h]
  exact isClosed_iInter fun q => isClosed_iInter fun r => isClosed_eq
    (continuous_apply _) ((continuous_apply q).mul (continuous_apply r))

instance compact : CompactSpace Ω := isCompact_iff_compactSpace.mp closed.isCompact

instance : MeasurableSpace Ω := borel Ω
instance : BorelSpace Ω := ⟨rfl⟩

def phase (ω : Ω) : D →* Circle where
  toFun := ω.val
  map_mul' := ω.property
  map_one' := by
    apply mul_left_cancel (a := ω.val 1)
    rw [← ω.property,one_mul,mul_one]

theorem continuous_phase (q : D) : Continuous (fun ω : Ω => phase ω q) :=
  (continuous_apply q).comp continuous_subtype_val

def value (q : D) (ω : Ω) : ℂ := (phase ω q : ℂ)

theorem continuous_value (q) : Continuous (value q) :=
  continuous_subtype_val.comp (continuous_phase q)

theorem separate {q : D} (hq : q ≠ 1) : ∃ ω : Ω, value q ω ≠ 1 := by
  obtain ⟨χ,hχ⟩ := CompactCharacters.separate hq
  let g := fun r => AddCircle.toCircle (χ r).toAdd
  have hg : g ∈ frequencies := by
    intro a b
    unfold g
    rw [map_mul]
    change AddCircle.toCircle ((χ a).toAdd + (χ b).toAdd) = _
    rw [AddCircle.toCircle_add]
  refine ⟨⟨g,hg⟩,?_⟩
  intro h
  have h₀ : g q = 1 := Subtype.ext h
  have he : (χ q).toAdd = (χ 1).toAdd := by
    apply AddCircle.injective_toCircle one_ne_zero
    rw [map_one]
    exact h₀.trans AddCircle.toCircle_zero.symm
  exact hχ (congrArg Multiplicative.ofAdd he)

abbrev haar := Ordering.uniform Ω

theorem integrable_value (q) : Integrable (value q) haar :=
  (continuous_value q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem orthogonal {q : D} (hq : q ≠ 1) : (∫ ω, value q ω ∂haar) = 0 := by
  obtain ⟨a,ha⟩ := separate hq
  have h := Ordering.left_preserves Ω a
  have he (ω : Ω) : value q (a*ω) = value q a * value q ω := rfl
  let z := ∫ ω, value q ω ∂haar
  have hz : value q a * z = z := by
    calc
      _ = ∫ ω, value q (a*ω) ∂haar := by simp only [he,integral_const_mul,z]
      _ = z := by
        rw [← integral_map h.measurable.aemeasurable (continuous_value q).aestronglyMeasurable,
          h.map_eq]
  by_contra hn
  exact ha (mul_right_cancel₀ hn (hz.trans (one_mul _).symm))

end Pythagorean.Spectrum
