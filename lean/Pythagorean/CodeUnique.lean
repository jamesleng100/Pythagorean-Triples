import Mathlib

/-!
# Measurable choice from a singleton section

Use Lusin–Souslin on the first projection of a Borel relation.
An arbitrary extension of its inverse serves on empty sections.
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace Filter Set Function
open scoped Topology

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Y]
  [StandardBorelSpace Z] [Nonempty Z]

theorem select_unique {r : Y → Z → Prop} (hm : MeasurableSet {p : Y × Z | r p.1 p.2})
    (hu : ∀ y z z', r y z → r y z' → z = z') :
    ∃ f : Y → Z, Measurable f ∧ ∀ y z, r y z → f y = z := by
  let V := {p : Y × Z | r p.1 p.2}
  letI : StandardBorelSpace V := hm.standardBorel
  let π : V → Y := fun p => p.val.1
  have hi : Injective π := by
    rintro ⟨⟨y,z⟩,hp⟩ ⟨⟨y',z'⟩,hq⟩ h
    change y = y' at h
    subst y'
    exact Subtype.ext (Prod.ext rfl (hu y z z' hp hq))
  have hπ : Measurable π := measurable_subtype_coe.fst
  have hg : Measurable (fun p : V => p.val.2) := measurable_subtype_coe.snd
  obtain ⟨f,hf,he⟩ := (hπ.measurableEmbedding hi).exists_measurable_extend hg (fun _ => inferInstance)
  exact ⟨f,hf,fun y z h => congrFun he ⟨(y,z),h⟩⟩

theorem limit_exists : ∃ f : (ℕ → ℂ) → ℂ, Measurable f ∧
    ∀ a z, Tendsto a atTop (𝓝 z) → f a = z := by
  refine select_unique (r := fun a z => Tendsto a atTop (𝓝 z)) ?_
    (fun _ _ _ ha hb => tendsto_nhds_unique ha hb)
  exact measurableSet_tendsto_fun
    (f := fun n (p : (ℕ → ℂ) × ℂ) => p.1 n)
    (fun n => (measurable_pi_apply n).comp measurable_fst) measurable_snd

def read : (ℕ → ℂ) → ℂ := Classical.choose limit_exists

theorem read_meas : Measurable read := (Classical.choose_spec limit_exists).1

theorem read_limit {a : ℕ → ℂ} {z : ℂ} (h : Tendsto a atTop (𝓝 z)) : read a = z :=
  (Classical.choose_spec limit_exists).2 a z h

end Pythagorean.Codes

