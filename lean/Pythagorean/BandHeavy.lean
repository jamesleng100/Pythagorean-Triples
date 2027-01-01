import Pythagorean.BandSelect
import Pythagorean.BandRows
import Pythagorean.BandRare

/-!
# The same heavy-value test works at all radii
-/

noncomputable section

namespace Pythagorean.Bands

open Gaussian Principal Finset Filter Cube
open scoped Classical

def signedCount (l : ℕ) := l * (l*l) * l

def cap (l : ℕ) := ((signedCount l + 1) * (signedCount l + 1)) * (l*l)

def gapList (C : Four → ℝ) (B : Finset ℝ) (i : Eight) :=
  gaps (enlarge (centres C i.1 B) B) B

def radiusStatus (U : D → ℝ) (C : Four → ℝ) (B : Finset ℝ) (N : ℕ) (η : ℝ) : Status :=
  fun r i q => Heavy U (gapList C B i) r N η (U q)

def sizeAt (L : Eight → Lattice) (U : D → ℝ) (C : Four → ℝ) (z : Lattice) :=
  width (entry U C (inputs L z))

variable {L : Eight → Lattice} {N l : ℕ} {U : D → ℝ} {B : Finset ℝ} {ε η : ℝ}

theorem signed_bound (C : Four → ℝ) (j : Four) (hB : B.card ≤ l) :
    (centres C j B).card * B.card ≤ signedCount l :=
  Nat.mul_le_mul ((centres_size _ _ _).trans (Nat.mul_le_mul hB (Nat.mul_le_mul hB hB))) hB

theorem gap_cap (C : Four → ℝ) (i : Eight) (hB : B.card ≤ l) :
    (gapList C B i).card ≤ cap l := by
  have hh := (enlarge_size (centres C i.1 B) B).trans (Nat.add_le_add_right (signed_bound C i.1 hB) 1)
  exact (gaps_size _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul hh hh) (Nat.mul_le_mul hB hB))

theorem radius_nested (U : D → ℝ) (C : Four → ℝ) (B : Finset ℝ) (N : ℕ) (η : ℝ) :
    Nested (radiusStatus U C B N η) := fun _ _ h _ _ ht => heavy_mono ht h

theorem rare_subset {R η' : ℝ} (hη : η ≤ η') (C : Four → ℝ) (i : Eight)
    (hb : ∀ q r, U (q*r) - U q - U r ∈ B) :
    (sample L N).filter (fun z => sizeAt L U C z ≤ R ∧
      ¬ radiusStatus U C B N η R i (inputs L z i)) ⊆
      rareSet L N i U (centres C i.1 B) B R η' (rowRatio i.1) := by
  intro z hz
  obtain ⟨hs,hw,hl⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hs,?_⟩,row_band hb hw i.1⟩
  exact fun h => hl (le_trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)) h)

theorem rarely_light (h : Structure) (hL : Separate L) (ha : Oblique L)
    (l : ℕ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (U : D → ℝ) (C : Four → ℝ) (B : Finset ℝ),
      B.card ≤ l → (∀ q r, U (q*r) - U q - U r ∈ B) →
      RarelyLight L N (radiusStatus U C B N η) (sizeAt L U C) ε := by
  choose θ hp ht using fun i => rare h hL ha i (signedCount l) he
  obtain ⟨j,_,hj⟩ := exists_min_image univ θ univ_nonempty
  refine ⟨θ j,hp j,?_⟩
  filter_upwards [eventually_all.mpr ht] with N hn
  intro U C B hB hb R hr i
  have hh := hn i U (centres C i.1 B) B R (rowRatio i.1) hb
    (signed_bound C i.1 hB) hr (row_ratio_slot i)
  rw [hits_filter]
  exact (Nat.cast_le.mpr (card_le_card
    (rare_subset (L := L) (N := N) (R := R) (hj i (mem_univ i)) C i hb))).trans hh.le

end Pythagorean.Bands

