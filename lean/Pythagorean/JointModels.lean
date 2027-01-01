import Pythagorean.JointResample
import Pythagorean.TailCriterion

/-!
# The two pretentious character approximations on a common sample

Both centers are independent of the sample. Only the first leg retains
a local character, and only the second leg retains a middle prime product.
-/

noncomputable section

namespace Pythagorean.Joint

open Sieve Successive Concentration Filter Spectrum
open scoped Topology

abbrev Phase := (i : Five) → Sample i → Circle

def mismatch (f : Param → Circle) (g : Phase) (i : Five) :=
  avg fun x => ‖(f (shape i x) : ℂ) - (g i x:ℂ)‖

def Models (f : Param → Circle) (g : Phase) :=
  Tendsto (mismatch f g) five (𝓝 0)

def low (χ η : D →* Circle) (z : Five → Circle) : Phase :=
  fun i x => (pool i).lowProduct x.1.2 (χ/η) * η (legOne (shape i x)) * z i

def high (δ : D →* Circle) (w : Five → Circle) : Phase :=
  fun i x => front δ (cutoff i) (shape i x) * w i

theorem first_identity (i : Five) (x : Sample i) (δ : D →* Circle) :
    δ (legOne (shape i x)) =
      (pool i).lowProduct x.1.2 δ * sideResidual .first δ (cutoff i) (shape i x) := by
  let a := shape i x
  have h₁ : truncation δ (cutoff i) a.first = (pool i).lowProduct x.1.2 δ :=
    (pool i).cut_first δ x.1.2 (ordered i.1 x.1.1) x.2
  have h₃ : truncation δ (cutoff i) a.third = 1 :=
    (pool i).cut_third δ x.1.2 (ordered i.1 x.1.1) x.2
  change δ (posNat a.first / posNat a.third) =
    _ * (stripped δ (cutoff i) a.first / stripped δ (cutoff i) a.third)
  rw [stripped,stripped,h₁,h₃,div_one,map_div,← mul_div_assoc,
    mul_comm (_ : Circle) (_ / _),div_mul_cancel]

variable {χ η : D →* Circle}

theorem first_model (h : SmallDiscrepancy (χ/η)) :
    ∃ z, Models (fun a => χ (legOne a)) (low χ η z) := by
  obtain ⟨z,hz⟩ := side_tails .first _ h
  refine ⟨z,hz.congr' (Eventually.of_forall fun i => ?_)⟩
  rw [← shape_mean,mismatch]
  apply avg_congr
  intro x
  have he : χ (legOne (shape i x)) = (χ/η) (legOne (shape i x)) * η (legOne (shape i x)) := by
    rw [MonoidHom.div_apply,div_mul_cancel]
  rw [he,first_identity,low,mul_right_comm _ (sideResidual _ _ _ _),
    Circle.coe_mul (_ * _) _,Circle.coe_mul (_ * _) _,← mul_sub,norm_mul,Circle.norm_coe,one_mul]

theorem local_second (h : LocalCharacter η) :
    Tendsto (fun i => avg fun x => ‖(η (legTwo (shape i x)):ℂ) - 1‖) five (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨d,e,hd,hh⟩ := h _ (half_pos he)
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop e] with l hl
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop d] with r hr
  filter_upwards with t
  obtain ⟨k,y,n⟩ := t
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (avg_nonneg fun _ => norm_nonneg _)]
  refine lt_of_le_of_lt (avg_le fun x => ?_) (half_lt_self he)
  exact (hh _ _ (shapes_local hd hr hl k y n _
    (Finset.mem_image_of_mem (shape (l,r,k,y,n)) (Finset.mem_univ x)))).le

theorem second_model (hl : LocalCharacter η) (h : SmallDiscrepancy (χ/η)) :
    ∃ w, Models (fun a => χ (legTwo a)) (high (χ/η) w) := by
  obtain ⟨w,hw⟩ := tail_estimate _ h
  have ht := (local_second hl).add hw
  rw [add_zero] at ht
  refine ⟨w,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => avg_nonneg fun _ => norm_nonneg _) (fun i => ?_)⟩
  rw [← shape_mean,← avg_add]
  refine avg_mono ?_
  intro x
  let a := shape i x
  let δ := χ/η
  have he : χ (legTwo a) = δ (legTwo a) * η (legTwo a) := by
    rw [show δ = χ/η from rfl,MonoidHom.div_apply,div_mul_cancel]
  have hh : δ (legTwo a) = front δ (cutoff i) a * residual δ (cutoff i) a := by
    rw [front,div_mul_cancel]
  change ‖(χ (legTwo a):ℂ) - (high δ w i x:ℂ)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (δ (legTwo a):ℂ) _).trans ?_
  apply add_le_add
  · rw [he,Circle.coe_mul,← mul_sub_one,norm_mul,Circle.norm_coe,one_mul]
  · rw [hh,high,Circle.coe_mul,Circle.coe_mul,← mul_sub,norm_mul,Circle.norm_coe,one_mul]

theorem middle_refresh (i : Five) (x y : Sample i) (δ : D →* Circle) (w : Five → Circle) :
    (high δ w i (refresh i x y) : ℂ) = (w i:ℂ) * (pool i).middle (primeValues δ) y.1.2 := by
  have ht : (front δ (cutoff i) (shape i (refresh i x y)):ℂ) =
      (pool i).middle (primeValues δ) (refresh i x y).1.2 :=
    (pool i).front_identity δ _ (ordered i.1 x.1.1) y.2
  rw [high,Circle.coe_mul,ht,refresh_middle,mul_comm]

end Pythagorean.Joint

