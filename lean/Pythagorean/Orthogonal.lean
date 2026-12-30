import Pythagorean.TranslateError
import Pythagorean.SelectorEstimate

/-!
# Orthogonality to relatively approximable events
-/

noncomputable section

namespace Pythagorean.Relative

open Set MeasureTheory Filter
open scoped symmDiff Topology

variable {Ω X : Type} {W : MeasurableSpace X} [m : MeasurableSpace X]
  [MeasurableSpace Ω] {μ : Measure X} {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {π : Ω → X} {S : Action μ} {T : Action ρ} {g : Ω → ℝ} {w : ℕ → Weights}

def translates (T : Action ρ) (g : Ω → ℝ) (p : Param) := g ∘ T.T (legRatio p)

def MixingTest (T : Action ρ) (w : ℕ → Weights) (g : Ω → ℝ) : Prop :=
  Integrable g ρ ∧ (∃ L : ℝ, 0 < L ∧ ∀ᵐ x ∂ρ, |g x| ≤ L) ∧
  Tendsto (fun N => energy ρ (translates T g) (w N)) atTop (𝓝 0)

theorem Approximable.orthogonal {A : Set X} (ha : Approximable S w W A) (hW : W ≤ m)
    (hp : MeasurePreserving π ρ μ)
    (he : ∀ q, ∀ᵐ x ∂ρ, π (T.T q x) = S.T q (π x))
    (hg : MixingTest T w g) (h : Uncorrelated ρ π (translates T g) W) :
    (∫ x in π ⁻¹' A, g x ∂ρ) = 0 := by
  classical
  obtain ⟨hg,⟨L,hl,hL⟩,ht⟩ := hg
  let f := translates T g
  have hf (p) : Integrable (f p) ρ := (T.preserves _).integrable_comp_of_integrable hg
  have hff (p q) : Integrable (fun x => f p x * f q x) ρ := by
    refine (hf p).mul_bdd (c := L) (hf q).aestronglyMeasurable ?_
    simp only [Real.norm_eq_abs]
    exact (T.preserves _).quasiMeasurePreserving.ae hL
  let a := ∫ x in π ⁻¹' A, g x ∂ρ
  change a = 0
  by_contra hn
  have hpos := half_pos (abs_pos.mpr hn)
  obtain ⟨I,hI,hA⟩ := ha.2 _ (div_pos hpos hl)
  let _ : Fintype I := Fintype.ofFinite I
  have hu : Tendsto (fun N => (Fintype.card I : ℝ) * Real.sqrt (energy ρ f (w N)))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using ht.sqrt.const_mul (Fintype.card I : ℝ)
  obtain ⟨N,⟨E,b,hE,hb,herr⟩,hc⟩ := (hA.and (hu.eventually (Iio_mem_nhds hpos))).exists
  let z := fun p => ∫ x in π ⁻¹' select E (b p), f p x ∂ρ
  have hs : |(w N).mean z| < |a|/2 :=
    (h.select_bound _ hp.measurable hW hf hff hE hb).trans_lt hc
  have he' : |a - (w N).mean z| < |a|/2 := by
    have hq (p) : |a - z p| ≤
        L * μ.real ((S.T (legRatio p) ⁻¹' A) ∆ select E (b p)) :=
      translated_difference hp he ha.1
        (select_measurable hE fun i => hW _ (hb p i)) hg hl.le hL (legRatio p)
    have hd := ((w N).abs_mean (fun p => a - z p)).trans ((w N).mean_mono hq)
    rw [Weights.mean_sub,Weights.mean_const,Weights.mean_mul] at hd
    exact hd.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ hl).mp herr))
  have hbnd := (abs_add_le (a - (w N).mean z) ((w N).mean z)).trans_lt (add_lt_add he' hs)
  rw [sub_add_cancel,add_halves] at hbnd
  exact lt_irrefl _ hbnd

end Pythagorean.Relative
