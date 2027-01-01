import Pythagorean.LawLeast
import Pythagorean.TranslateError
import Pythagorean.LawSelector

/-!
# Orthogonality along an arbitrary family of weighted translates
-/

noncomputable section

namespace Pythagorean.Relative.Family

open Set MeasureTheory Filter
open scoped symmDiff Topology

variable {ι Ω X : Type} {W : MeasurableSpace X} [m : MeasurableSpace X]
  [MeasurableSpace Ω] {μ : Measure X} {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {π : Ω → X} {S : Action μ} {T : Action ρ} {g : Ω → ℝ} {w : Family ι}

def translates (w : Family ι) (T : Action ρ) (g : Ω → ℝ) (p : Param) := g ∘ T.T (w.r p)

def MixingTest (T : Action ρ) (w : Family ι) (g : Ω → ℝ) : Prop :=
  Integrable g ρ ∧ (∃ L : ℝ, 0 < L ∧ ∀ᵐ x ∂ρ, |g x| ≤ L) ∧
  Tendsto (fun N => energy ρ (translates w T g) (w.u N)) w.lim (𝓝 0)

theorem Approximable.majorized {A : Set X} (ha : Approximable S w W A) (hW : W ≤ m)
    (hp : MeasurePreserving π ρ μ)
    (he : ∀ q, ∀ᵐ x ∂ρ, π (T.T q x) = S.T q (π x))
    (hg : Integrable g ρ) (hb : ∃ L : ℝ, 0 < L ∧ ∀ᵐ x ∂ρ, |g x| ≤ L)
    {cap : Param → Param → ℝ} (ht : Tendsto (fun i => doubleMean (w.u i) cap) w.lim (𝓝 0))
    (h : Majorized ρ π (translates w T g) W cap) :
    (∫ x in π ⁻¹' A, g x ∂ρ) = 0 := by
  classical
  obtain ⟨L,hl,hL⟩ := hb
  let f := translates w T g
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
  have hu : Tendsto (fun N => (Fintype.card I : ℝ) * Real.sqrt (doubleMean (w.u N) cap))
      w.lim (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using ht.sqrt.const_mul (Fintype.card I : ℝ)
  obtain ⟨N,⟨E,b,hE,hb,herr⟩,hc⟩ := (hA.and (hu.eventually (Iio_mem_nhds hpos))).exists
  let z := fun p => ∫ x in π ⁻¹' select E (b p), f p x ∂ρ
  have hs : |(w.u N).mean z| < |a|/2 :=
    (h.select_bound _ hp.measurable hW hf hff hE hb).trans_lt hc
  have he' : |a - (w.u N).mean z| < |a|/2 := by
    have hq (p) : |a - z p| ≤
        L * μ.real ((S.T (w.r p) ⁻¹' A) ∆ select E (b p)) :=
      translated_difference hp he ha.1
        (select_measurable hE fun i => hW _ (hb p i)) hg hl.le hL (w.r p)
    have hd := ((w.u N).abs_mean (fun p => a - z p)).trans ((w.u N).mean_mono hq)
    rw [Weights.mean_sub,Weights.mean_const,Weights.mean_mul] at hd
    exact hd.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ hl).mp herr))
  have hbnd := (abs_add_le (a - (w.u N).mean z) ((w.u N).mean z)).trans_lt (add_lt_add he' hs)
  rw [sub_add_cancel,add_halves] at hbnd
  exact lt_irrefl _ hbnd

theorem Approximable.orthogonal {A : Set X} (ha : Approximable S w W A) (hW : W ≤ m)
    (hp : MeasurePreserving π ρ μ)
    (he : ∀ q, ∀ᵐ x ∂ρ, π (T.T q x) = S.T q (π x))
    (hg : MixingTest T w g) (h : Uncorrelated ρ π (translates w T g) W) :
    (∫ x in π ⁻¹' A, g x ∂ρ) = 0 :=
  ha.majorized (cap := fun p q => |correlation ρ (translates w T g) p q|)
    hW hp he hg.1 hg.2.1 hg.2.2 h.majorized

end Pythagorean.Relative.Family
