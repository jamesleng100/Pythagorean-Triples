import Pythagorean.SeparateCharacters
import Pythagorean.HaarOrder

/-!
# The discrete dual admits no nontrivial null sequence

Pointwise convergence to one in every character would force the
Haar integrals of the evaluations to converge to one, while
orthogonality makes each integral zero.
-/

noncomputable section

namespace Pythagorean.DiscreteDual

open Set MeasureTheory TopologicalSpace Filter
open scoped Topology

def frequencies (G : Type) [CommGroup G] : Subgroup (G → Circle) where
  carrier := {f | ∀ q r, f (q*r) = f q * f r}
  one_mem' := by simp
  mul_mem' := by
    intro f g hf hg q r
    simp only [Pi.mul_apply,show f (q*r) = _ from hf q r,show g (q*r) = _ from hg q r]
    ac_rfl
  inv_mem' := by
    intro f hf q r
    simp only [Pi.inv_apply,show f (q*r) = _ from hf q r,mul_inv_rev,mul_comm]

abbrev Ω (G : Type) [CommGroup G] := ↥(frequencies G)

variable {G : Type} [CommGroup G]

theorem closed : IsClosed (frequencies G : Set (G → Circle)) := by
  have h : (frequencies G : Set (G → Circle)) =
      ⋂ q : G, ⋂ r : G, {f | f (q*r) = f q * f r} := by
    ext f
    simp [frequencies]
  rw [h]
  exact isClosed_iInter fun q => isClosed_iInter fun r => isClosed_eq
    (continuous_apply _) ((continuous_apply q).mul (continuous_apply r))

instance compact : CompactSpace (Ω G) := isCompact_iff_compactSpace.mp (closed (G := G)).isCompact

instance : MeasurableSpace (Ω G) := borel (Ω G)
instance : BorelSpace (Ω G) := ⟨rfl⟩

def phase (ω : Ω G) : G →* Circle where
  toFun := ω.val
  map_mul' := ω.property
  map_one' := by
    apply mul_left_cancel (a := ω.val 1)
    rw [← ω.property,one_mul,mul_one]

theorem continuous_phase (q : G) : Continuous (fun ω : Ω G => phase ω q) :=
  (continuous_apply q).comp continuous_subtype_val

def value (q : G) (ω : Ω G) : ℂ := (phase ω q : ℂ)

theorem continuous_value (q : G) : Continuous (value q) :=
  continuous_subtype_val.comp (continuous_phase q)

theorem separate {q : G} (hq : q ≠ 1) : ∃ ω : Ω G, value q ω ≠ 1 := by
  obtain ⟨χ,hχ⟩ := CompactCharacters.separate hq
  let g := fun r => AddCircle.toCircle (χ r).toAdd
  have hg : g ∈ frequencies G := by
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

abbrev haar (G : Type) [CommGroup G] := Ordering.uniform (Ω G)

theorem integrable_value (q : G) : Integrable (value q) (haar G) :=
  (continuous_value q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem orthogonal {q : G} (hq : q ≠ 1) : (∫ ω, value q ω ∂haar G) = 0 := by
  obtain ⟨a,ha⟩ := separate hq
  have h := Ordering.left_preserves (Ω G) a
  have he (ω : Ω G) : value q (a*ω) = value q a * value q ω := rfl
  let z := ∫ ω, value q ω ∂haar G
  have hz : value q a * z = z := by
    calc
      _ = ∫ ω, value q (a*ω) ∂haar G := by simp only [he,integral_const_mul,z]
      _ = z := by
        rw [← integral_map h.measurable.aemeasurable (continuous_value q).aestronglyMeasurable,
          h.map_eq]
  by_contra hn
  exact ha (mul_right_cancel₀ hn (hz.trans (one_mul _).symm))

theorem no_sequence {x : ℕ → G} (hn : ∀ n, x n ≠ 1)
    (h : ∀ χ : G →* Circle, Tendsto (fun n => χ (x n)) atTop (𝓝 1)) : False := by
  have hl : Tendsto (fun n => ∫ ω, value (x n) ω ∂haar G) atTop
      (𝓝 (∫ _ω : Ω G, (1:ℂ) ∂haar G)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (continuous_value (x n)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => (Circle.norm_coe _).le)
      (Eventually.of_forall fun ω => ?_)
    have hc : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
    exact (hc.tendsto _).comp (h (phase ω))
  have ht : Tendsto (fun n => ∫ ω, value (x n) ω ∂haar G) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (orthogonal (hn n)).symm)
  simpa using tendsto_nhds_unique ht hl

end Pythagorean.DiscreteDual

