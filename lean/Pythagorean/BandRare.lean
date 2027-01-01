import Pythagorean.BandTest

/-!
# Uniform exclusion of light inputs in a narrow band

Only the cardinality of the defect set and the number of centres
enter the choice of the lightness threshold. In particular that
threshold is independent of the radius.
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Cube Finset Filter
open scoped Classical

variable {L : Eight → Lattice} {N k : ℕ} {i : Eight} {δ R : ℝ}
    {U : D → ℝ} {S B : Finset ℝ}

def outside (U : D → ℝ) (S B : Finset ℝ) (R : ℝ) (N : ℕ) (η : ℝ) (q : D) :=
  ¬ Heavy U (gaps (enlarge S B) B) R N η (U q)

def rareSet (L : Eight → Lattice) (N : ℕ) (i : Eight) (U : D → ℝ)
    (S B : Finset ℝ) (R η : ℝ) (F : (Eight → D) →* D) :=
  (marked L N i (outside U S B R N η)).filter fun z => Within S R (U (F (inputs L z)))

theorem weighted_marked (hb : ∀ q r, U (q*r) - U q - U r ∈ B)
    (hr : 0 ≤ R) (hk : S.card * B.card ≤ k) (s : Finset Lattice) (f : Lattice → D)
    (hh : δ * scale N ≤ ((s.filter (fun z => Within S R (U (f z)))).card:ℝ)) :
    ∃ A : Finset D, 0 < A.card ∧
      (1/(4*((k:ℝ)+1)) * δ) * scale N ≤ ∑ z ∈ s, Spectrum.coefficient A (f z) ∧
      ∀ n m : D, 0 < Spectrum.coefficient A (n/m) →
        Within (gaps (enlarge S B) B) (4*R) (U n-U m) := by
  let t := s.filter (fun z => Within S R (U (f z)))
  have hx (q : D) (hq : q ∈ t.image f) : Within S R (U q) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hz).2
  obtain ⟨A,hA,hf,hs⟩ := majorant hb hr S (t.image f) hx
  let c := 1/(4*((k:ℝ)+1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨A,hA,?_,hs⟩
  calc
    _ = c * (δ * scale N) := mul_assoc _ _ _
    _ ≤ c * t.card := mul_le_mul_of_nonneg_left hh hc.le
    _ = ∑ _ ∈ t, c := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ z ∈ t, Spectrum.coefficient A (f z) := by
      refine sum_le_sum fun z hz => le_trans ?_ (hf _ (mem_image_of_mem f hz))
      have hk' : (S.card:ℝ) * B.card ≤ k := by exact_mod_cast hk
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [hk'])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (coefficient_bounds _ _).1

theorem rare (h : Structure) (hL : Separate L) (ha : Oblique L)
    (i : Eight) (k : ℕ) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (U : D → ℝ) (S B : Finset ℝ) (R : ℝ) (F : (Eight → D) →* D),
      (∀ q r, U (q*r) - U q - U r ∈ B) → S.card * B.card ≤ k → 0 ≤ R →
      (∀ q, F (singleSlot i q) = q) →
      ((rareSet L N i U S B R η F).card:ℝ) < δ * scale N := by
  let β := 1/(4*((k:ℝ)+1)) * δ
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨d,α,hα,ht⟩ := masked_detect h hL ha (half_pos hβ) i
  let η := (α^2 * (β/2))/(64*(d:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have he : 64*(d:ℝ)*η < α^2 * (β/2) := by
    have hu : η*(64*(d:ℝ)+1) = α^2 * (β/2) := div_mul_cancel₀ _ (by positivity)
    linarith only [hu,hη]
  refine ⟨η,hη,?_⟩
  filter_upwards [ht] with N hn
  intro U S B R F hb hk hr hF
  let P := outside U S B R N η
  let s := marked L N i P
  let f := fun z => F (inputs L z)
  by_contra! hh
  obtain ⟨A,hA,hf,hs⟩ := weighted_marked (N := N) (δ := δ) hb hr hk s f hh
  obtain ⟨t,ht,hl,hw⟩ := hn P
  have hn' := scale_pos N
  have hc : (s.card:ℝ) ≤ 4*scale N :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (region_card L N)
  have hd' := detect hA hn' hβ (by positivity : 0 ≤ α * scale N) hc hf (hw F hF)
  have hu := lattice_excess (Separate_nonzero hL i) hη.le hs ht hl
  have hx := hd'.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  linarith only [hx,mul_lt_mul_of_pos_right he (pow_pos hn' 2)]

end Pythagorean.Bands

