import Pythagorean.BandSpectrum

/-!
# A weighted character test and its second moment
-/

noncomputable section

namespace Pythagorean.Bands

open MeasureTheory Spectrum Principal Finset
open scoped Classical

variable {X Y : Type} {s : Finset X} {f : X → D} {A : Finset D}
    {d : ℕ} {t : Fin d → Finset Y} {g : Y → D} {B δ κ : ℝ}

def excess (A : Finset D) (t : Fin d → Finset Y) (g : Y → D) :=
  ∑ r, ∑ x ∈ t r, ∑ y ∈ t r, Spectrum.coefficient A (g x / g y)

theorem energy_average {μ : Measure (DiscreteDual.Ω D)} [IsProbabilityMeasure μ] (h : Represents μ A)
    (t : Fin d → Finset Y) (g : Y → D) :
    Integrable (energy t g) μ ∧ (∫ ω, energy t g ω ∂μ) = excess A t g := by
  have hi (r : Fin d) : Integrable (fun ω => ‖wave (t r) g ω‖^2) μ :=
    ((wave_continuous _ _).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold energy
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact sum_congr rfl fun i _ => wave_second h _ _

theorem detect (hA : 0 < A.card) (hb : 0 < B) (hd : 0 < δ) (hk : 0 ≤ κ) (hs : (s.card : ℝ) ≤ 4*B)
    (hf : δ*B ≤ ∑ x ∈ s, Spectrum.coefficient A (f x))
    (h : ∀ ω : DiscreteDual.Ω D, δ/2*B ≤ ‖wave s f ω‖ → ∃ r, κ ≤ ‖wave (t r) g ω‖) :
    κ^2 * (δ/2) ≤ 4 * excess A t g := by
  obtain ⟨μ,hp,hμ⟩ := spectral hA
  letI := hp
  obtain ⟨hi,he⟩ := energy_average hμ t g
  have hi' : Integrable (fun ω => (wave s f ω).re) μ :=
    (Complex.continuous_re.comp (wave_continuous _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound (ω : DiscreteDual.Ω D) : κ^2 * (wave s f ω).re ≤
      κ^2 * (δ/2*B) + 4*B * energy t g ω := by
    have hr := Complex.re_le_norm (wave s f ω)
    by_cases hh : δ/2*B ≤ ‖wave s f ω‖
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [mul_comm (4*B)]
      exact mul_le_mul_of_nonneg_left (hr.trans ((wave_norm _ _ _).trans hs)) (sq_nonneg κ)
        |>.trans (mul_le_mul_of_nonneg_right (large_energy hk (h ω hh)) (by positivity))
    have hn : 0 ≤ energy t g ω := sum_nonneg fun _ _ => sq_nonneg _
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hr.trans (not_le.mp hh).le) (sq_nonneg κ))
      (mul_nonneg (by positivity) hn)
  have hh := integral_mono (hi'.const_mul (κ^2))
    ((integrable_const _).add (hi.const_mul (4*B))) hbound
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,he,wave_average hμ] at hh
  apply le_of_mul_le_mul_right _ hb
  linarith only [hh,mul_le_mul_of_nonneg_left hf (sq_nonneg κ)]

end Pythagorean.Bands

