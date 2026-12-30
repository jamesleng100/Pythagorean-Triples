import Pythagorean.Centered
import Pythagorean.Mean
import Pythagorean.Energy

/-!
# Reduction to the squared conditional correlations of bounded functions
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter
open scoped Topology

variable {V ι : Type*} {W : MeasurableSpace V} [m : MeasurableSpace V]
  {ν : Measure V} [IsProbabilityMeasure ν] {S : Action ν}
  {f g : V → ℝ} {A : Set V} {q : D} {u : ι → Weights} {F : Filter ι}

omit [IsProbabilityMeasure ν] in
theorem pairNorm_nonneg (S : Action ν) (A : Set V) (f : V → ℝ) (q : D) :
    0 ≤ pairNorm S A f q W :=
  integral_nonneg fun _ => norm_nonneg _

omit [IsProbabilityMeasure ν] in
theorem pairNorm_bound (S : Action ν) (ha : MeasurableSet A) (hf : Integrable f ν) (q : D) :
    pairNorm S A f q W ≤ ∫ x, ‖f x‖ ∂ν := by
  have hi : Integrable (fun x => f (S.T q x)) ν :=
    (S.preserves _).integrable_comp_of_integrable hf
  refine (integral_norm_condExp_le (m := W) (μ := ν) (pairTest S A f q)).trans ?_
  have hle : (∫ x, ‖pairTest S A f q x‖ ∂ν) ≤ ∫ x, ‖f (S.T q x)‖ ∂ν := by
    refine integral_mono (hi.indicator ha).norm hi.norm (fun x => ?_)
    by_cases hx : x ∈ A <;> simp [pairTest,hx]
  exact hle.trans_eq ((S.preserves q).integral_comp (S.embedding q) (fun x => ‖f x‖))

omit [IsProbabilityMeasure ν] in
theorem pairNorm_approx (S : Action ν) (ha : MeasurableSet A)
    (hf : Integrable f ν) (hg : Integrable g ν) (q : D) :
    pairNorm S A f q W ≤ pairNorm S A g q W + (∫ x, ‖f x - g x‖ ∂ν) := by
  have hsub : pairTest S A (f - g) q = pairTest S A f q - pairTest S A g q := by
    funext x
    by_cases hx : x ∈ A <;> simp [pairTest, hx]
  have hi (φ : V → ℝ) (hφ : Integrable φ ν) : Integrable (pairTest S A φ q) ν :=
    ((S.preserves q).integrable_comp_of_integrable hφ).indicator ha
  let p := fun h => ν[pairTest S A h q | W]
  have hp (h : V → ℝ) : Integrable (fun x => ‖p h x‖) ν := integrable_condExp.norm
  have e : p (f-g) =ᵐ[ν] p f - p g := by
    unfold p
    rw [hsub]
    exact condExp_sub (hi _ hf) (hi _ hg) _
  refine le_trans ?_ (add_le_add le_rfl (pairNorm_bound (W := W) S ha (hf.sub hg) q))
  unfold pairNorm
  rw [← integral_add (hp g) (hp (f-g))]
  refine integral_mono_ae (hp f) ((hp g).add (hp (f-g))) ?_
  filter_upwards [e] with x hx
  change ‖p f x‖ ≤ ‖p g x‖ + ‖p (f-g) x‖
  rw [hx, Pi.sub_apply]
  have hl := norm_add_le (p g x) (p f x - p g x)
  rwa [show p g x + (p f x - p g x) = p f x by ring] at hl

def pairEnergy (S : Action ν) (A : Set V) (f : V → ℝ) (q : D)
    (W : MeasurableSpace V) : ℝ :=
  letI : MeasurableSpace V := m
  ∫ x, ((ν[pairTest S A f q | W]) x)^2 ∂ν

theorem pairNorm_square (S : Action ν) (A : Set V) (q : D)
    (hb : ∃ L : ℝ, ∀ᵐ v ∂ν, |f v| ≤ L) :
    (pairNorm S A f q W)^2 ≤ pairEnergy S A f q W := by
  let p := ν[pairTest S A f q | W]
  obtain ⟨L,hb⟩ := hb
  have h1 : ∀ᵐ x ∂ν, |pairTest S A f q x| ≤ |L| := by
    filter_upwards [(S.preserves q).quasiMeasurePreserving.ae hb] with x hx
    by_cases h : x ∈ A
    · simpa [pairTest, h] using hx.trans (le_abs_self _)
    · simp [pairTest, h]
  have h2 : ∀ᵐ x ∂ν, |p x| ≤ |L| := ae_bdd_abs_condExp_of_ae_bdd_abs h1
  have hi : Integrable p ν := integrable_condExp
  have hsq : Integrable (fun x => ‖p x‖^2) ν := by
    simp only [sq]
    refine hi.norm.mul_bdd (c := |L|) hi.norm.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, abs_abs] using h2
  have hm : pairNorm S A f q W * ν.real univ ≤ (∫ x, ‖p x‖ ∂ν) := by
    rw [probReal_univ,mul_one]
    exact le_rfl
  have h := Reference.second_moment (pairNorm_nonneg _ _ _ _) hi.norm hsq hm
  rw [probReal_univ,mul_one] at h
  simpa only [pairEnergy, p, Real.norm_eq_abs, sq_abs] using h

/-- The pair estimate in squared L² form. Only bounded centred inputs
    and indicator partners are needed. -/
def SquareMixing (S : Action ν) (u : ι → Weights) (F : Filter ι) (W : MeasurableSpace V) : Prop :=
  letI : MeasurableSpace V := m
  ∀ (f : V → ℝ), Integrable f ν → Centered ν W f → (∃ L : ℝ, ∀ᵐ v ∂ν, |f v| ≤ L) →
    ∀ A : Set V, MeasurableSet A → ∀ j : Param → ℕ, (j = Param.second ∨ j = Param.third) →
      Tendsto (fun i => (u i).mean fun p => pairEnergy S A f (ratio j p) W) F (𝓝 0)


theorem SquareMixing.ratio (h : SquareMixing S u F W) (hW : W ≤ m) :
    RatioMixing S u F W := by
  intro f hf hc A ha j hj
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨g,hg,hcg,hbg,herr⟩ := hc.approximate hW hf (half_pos he)
  let z : Param → ℝ := fun p => pairNorm S A g (Pythagorean.ratio j p) W
  let b : Param → ℝ := fun p => pairEnergy S A g (Pythagorean.ratio j p) W
  have hb : Tendsto (fun i => (u i).mean b) F (𝓝 0) := h g hg hcg hbg A ha j hj
  have he2 : 0 < (ε/2)^2 := by positivity
  filter_upwards [hb.eventually (Iio_mem_nhds he2)] with i hi
  have hz : ((u i).mean z)^2 < (ε/2)^2 :=
    ((u i).square_mean_le z).trans_lt (((u i).mean_mono
      (fun p => pairNorm_square (W := W) S A (Pythagorean.ratio j p) hbg)).trans_lt hi)
  have hlt : (u i).mean z < ε/2 := by nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    ((u i).mean_nonneg (fun p => pairNorm_nonneg (W := W) S A f (Pythagorean.ratio j p)))]
  have hm := (u i).mean_mono (fun p =>
    pairNorm_approx (W := W) S ha hf hg (Pythagorean.ratio j p))
  rw [Weights.mean_add,Weights.mean_const] at hm
  exact hm.trans_lt ((add_lt_add hlt herr).trans_eq (add_halves _))

end Pythagorean

