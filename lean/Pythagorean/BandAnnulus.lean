import Pythagorean.BandTogether

/-!
# From all scales to one annulus

All constants below can be chosen before the function, the offsets and
the set of successful points. Only the radius is chosen afterwards.
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Finset Cube Infinitesimal Filter
open scoped Classical

def Fits (c ε : ℝ) (v : Four → ℝ) :=
  0 < width v ∧ ∃ s t, Safe c s t ∧ |contrast s t v| ≤ ε * width v

theorem annulus (h : Structure) {L : Eight → Lattice} (hL : Separate L) (ho : Oblique L)
    (l : ℕ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (U : D → ℝ) (C : Four → ℝ) (ε : ℝ) (E : Finset Lattice),
      bounded U l → E ⊆ sample L N → δ * scale N ≤ E.card → 12*ε ≤ c →
      (∀ z ∈ E, Fits c ε (entry U C (inputs L z))) →
      ∃ (R : ℝ) (F : Finset Lattice), 0 < R ∧ F ⊆ E ∧ γ * scale N ≤ F.card ∧
        ∀ z ∈ F, R ≤ sizeAt L U C z ∧ sizeAt L U C z ≤ max 1 (612/c) * R := by
  obtain ⟨κ,τ,hk,hk',hk'',hτ,hτ'⟩ := positive_portion hδ
  obtain ⟨η,hη,ht⟩ := rarely_light h hL ho l (by positivity : 0 < τ/32)
  let γ := min τ (portion (cap l) η ^ 7 * (τ/16))
  have hγ : 0 < γ := lt_min hτ (mul_pos (pow_pos (portion_pos _ hη) _) (by positivity))
  refine ⟨γ,hγ,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht] with N hn hN
  rintro U C ε E ⟨B,hB,hb⟩ hE hbig he hf
  let ρ := sizeAt L U C
  have hp (z) (hz : z ∈ E) : 0 < ρ z := (hf z hz).1
  have hs := scale_pos N
  by_cases ha : ∀ b, 0 < b → hits E (fun z => ρ z = b) ≤ τ * scale N
  · obtain ⟨i,F,hF,hsize,hd⟩ := gather hn hη hB hL hE hδ hbig hk hk' hk'' hτ hτ'
      hp ha (hN U C B hB hb)
    have hlarge : γ * scale N ≤ F.card :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le).trans hsize
    have hpos : (0:ℝ) < F.card := (mul_pos hγ hs).trans_le hlarge
    obtain ⟨w,hw,hmin⟩ := exists_min_image F ρ (card_pos.mp (Nat.cast_pos.mp hpos))
    refine ⟨ρ w,F,hp _ (hF hw),hF,hlarge,fun z hz => ⟨hmin z hz,?_⟩⟩
    obtain ⟨_,s,t,hst,hfit⟩ := hf z (hF hz)
    exact (compare_widths hc hst he hfit (hd z hz w hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp w (hF hw)).le)
  push Not at ha
  obtain ⟨b,hb',ha'⟩ := ha
  rw [hits_filter] at ha'
  refine ⟨b,E.filter (fun z => ρ z = b),hb',filter_subset _ _,
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le).trans ha'.le,?_⟩
  intro z hz
  have hh : sizeAt L U C z = b := (mem_filter.mp hz).2
  rw [hh]
  exact ⟨le_rfl,le_mul_of_one_le_left hb'.le (le_max_left _ _)⟩

end Pythagorean.Bands

