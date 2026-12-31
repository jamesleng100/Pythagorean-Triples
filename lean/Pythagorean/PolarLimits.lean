import Pythagorean.RealClusters
import Pythagorean.ComplexMatch

/-!
# Finitely many nonzero local limits from all circle tests
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter Bohr
open scoped Topology

def absPhase (t : ℝ) : ℂˣ →* Circle where
  toFun u := Circle.exp (t * logSize u)
  map_one' := by simp [logSize]
  map_mul' u v := by rw [logSize_mul,mul_add,Circle.exp_add]

theorem abs_phase (t : ℝ) (u : ℂˣ) : absPhase t u = Circle.exp (t * logSize u) := rfl

def polarUnit (r : ℝ) (z : Circle) : ℂˣ := Units.mk0 ((Real.exp r:ℂ) * (z:ℂ))
  (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne') (by
    exact norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero)))

def Limits (f : D → ℂˣ) := ∃ B : Set ℂˣ, B.Finite ∧
  ∀ U : Ultrafilter D, (U : Filter D) ≤ near → ∃ b ∈ B, Tendsto (fun q => (f q:ℂ)) U (𝓝 (b:ℂ))

theorem polar_limits {f : D → ℂˣ}
    (ha : {z | MapClusterPt z near (direction ∘ f)}.Finite)
    (hr : ∀ t : ℝ, {z | MapClusterPt z near (absPhase t ∘ f)}.Finite) :
    Limits f := by
  obtain ⟨B,hB,h⟩ := finite_logs (g := logSize ∘ f) hr
  refine ⟨_,hB.image2 polarUnit ha,fun U hu => ?_⟩
  obtain ⟨r,hb,ht⟩ := h U hu
  obtain ⟨z,_,hz⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (direction ∘ f)) (by simp)
  have hd : Tendsto (direction ∘ f) U (𝓝 z) := hz
  have he := mapClusterPt_iff_ultrafilter.mpr ⟨U,hu,hd⟩
  refine ⟨polarUnit r z,⟨_,hb,_,he,rfl⟩,?_⟩
  have hw : Continuous (fun u : Circle => (u:ℂ)) := continuous_subtype_val
  have hh := ((Complex.continuous_ofReal.tendsto _).comp ht.rexp).mul ((hw.tendsto _).comp hd)
  exact hh.congr' (Eventually.of_forall fun q => polar (f q))

end Pythagorean.Local

