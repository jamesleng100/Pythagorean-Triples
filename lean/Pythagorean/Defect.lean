import Pythagorean.ArithRelation
import Mathlib.Topology.Compactness.Compact

/-!
# Two consequences of an almost everywhere transport law

A lift up to one fixed finite set forces finite defect. Compactness of
the kernel implies finite orbits for a continuous action on discrete labels.
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter

variable {A H Λ Y : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {T : Action μ}
  {h : D → Y → H}

theorem defect_of_near (ht : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y))
    (hm : ∀ q r, ∀ᵐ y ∂μ, h (q*r) y = h r y * h q (T.T r y)) : FiniteDefect γ := by
  classical
  let f : H × H × H → Λ := fun t => (σ t.1)⁻¹ * σ t.2.1 * σ t.2.2
  refine ⟨(L ×ˢ L ×ˢ L).image f,?_⟩
  intro q r
  have hy : ∀ᵐ y ∂μ, Near σ γ L (q*r) (h (q*r) y) ∧ Near σ γ L r (h r y) ∧
      Near σ γ L q (h q (T.T r y)) ∧ h (q*r) y = h r y * h q (T.T r y) := by
    filter_upwards [ht (q*r), ht r, (T.preserves r).quasiMeasurePreserving.ae (ht q),
      hm q r] with y ha hb hc hd
    exact ⟨ha,hb,hc,hd⟩
  obtain ⟨y,⟨a,ha,ea⟩,⟨b,hb,eb⟩,⟨c,hc,ec⟩,e⟩ := hy.exists
  refine ⟨f (a,b,c),Finset.mem_image.mpr ⟨(a,b,c),Finset.mem_product.mpr
    ⟨ha,Finset.mem_product.mpr ⟨hb,hc⟩⟩,rfl⟩,?_⟩
  rw [e, map_mul, eb, ec] at ea
  change γ (q*r) = γ q * γ r * ((σ a)⁻¹ * σ b * σ c)
  calc
    _ = (σ a)⁻¹ * (σ a * γ (q*r)) := (inv_mul_cancel_left _ _).symm
    _ = _ := by rw [← ea]; ac_rfl

theorem small_of_compact [TopologicalSpace H] [TopologicalSpace A] [DiscreteTopology A]
    (hk : IsCompact {g | σ g = 1}) (hc : ∀ x : A, Continuous (fun g => R g x)) :
    SmallKernel σ R := by
  classical
  intro x
  have hf := (hk.image (hc x)).finite_of_discrete
  exact ⟨hf.toFinset,fun g hg => hf.mem_toFinset.mpr ⟨g,hg,rfl⟩⟩

end Pythagorean.Labels
