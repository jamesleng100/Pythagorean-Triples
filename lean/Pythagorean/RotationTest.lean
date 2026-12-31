import Pythagorean.Rotation
import Pythagorean.CompactJoining
import Pythagorean.CompactLaw

/-!
# Invariance in the first coordinate for compact homomorphisms

The rotation need not have dense image. Take a jointly ergodic
invariant probability. The ratios of the sample coordinates do
not depend on the initial point.
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Filter TopologicalSpace Relative
open scoped Topology

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι} {w : ℕ → Weights}

theorem RepresentationProblem.rotation (h : RepresentationProblem w u P) :
    RotationTest u P := by
  intro G _ _ _ _ _ η f hf q
  let _ : MetricSpace G := metrizableSpaceMetric G
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let T := fun (a : D) (x : G) => η a * x
  have hc (a) : Continuous (T a) := continuous_const.mul continuous_id
  have hcomm (a b) : Function.Commute (T a) (T b) := fun x => mul_left_comm _ _ _
  obtain ⟨μ,hμ,he⟩ := Invariant.exists_ergodic_invariant T hc hcomm
  let S : Action (μ : Measure G) := {
    T := T
    one x := by simp [T]
    mul a b x := by simp [T,mul_assoc]
    preserves := hμ
  }
  have ho := (h μ S hc he).1
  have hca : CompactAction S := ⟨(· * ·),η,continuous_mul,fun _ => rfl⟩
  obtain ⟨J,hJ⟩ := Joining.exists_limit (fun i => (u i).joining S) P
  have hw : WeightedLimit S u P J :=
    fun _ _ _ ha hb hc => Joining.tendsto_boxes hJ ha hb hc
  let g := fun t : Three G => f (t.1 / t.2.2,t.2.1 / t.2.2)
  have hg : Continuous g := hf.comp ((continuous_fst.div
    (continuous_snd.comp continuous_snd)).prodMk
    ((continuous_fst.comp continuous_snd).div (continuous_snd.comp continuous_snd)))
  refine Joining.translate_limit hJ (hw.compact_product hca ho) q (hc q) hg
    (f := fun p => f (η (legOne p),η (legTwo p)))
    (f' := fun p => f (η q * η (legOne p),η (legTwo p))) ?_ ?_
  · intro p x
    change f (η (posNat p.first) * x / (η (posNat p.third) * x),
      η (posNat p.second) * x / (η (posNat p.third) * x)) = _
    simp only [legOne,legTwo,map_div,mul_div_mul_right_eq_div]
  · intro p x
    change f (η q * (η (posNat p.first) * x) / (η (posNat p.third) * x),
      η (posNat p.second) * x / (η (posNat p.third) * x)) = _
    rw [mul_div_assoc,mul_div_mul_right_eq_div,mul_div_mul_right_eq_div,
      legOne,legTwo,map_div,map_div]

end Pythagorean
