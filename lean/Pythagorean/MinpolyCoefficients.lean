import Pythagorean.PureTower

/-!
# Detecting separability over a smaller field by finitely many coefficients

For a purely inseparable extension, the minimal polynomial of a separable
element is unchanged. Conversely, when the coefficients descend, so does
separability of its root.
-/

noncomputable section

namespace Pythagorean.Faces

open Polynomial Set

variable {E : Type} [Field E] {L B : Subfield E} {x : E}

def minCoeffs (B : Subfield E) (x : E) : Set E :=
  range fun n : ℕ => ((minpoly B x).coeff n : E)

theorem finite_minCoeffs (B : Subfield E) (x : E) : (minCoeffs B x).Finite := by
  let f := fun n : ℕ => ((minpoly B x).coeff n : E)
  refine (((minpoly B x).support.finite_toSet.image f).insert 0).subset ?_
  rintro _ ⟨n,rfl⟩
  by_cases hn : (minpoly B x).coeff n = 0
  · exact Or.inl (congrArg Subtype.val hn)
  exact Or.inr (mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hn))

theorem minCoeffs_subset (B : Subfield E) (x : E) : minCoeffs B x ⊆ B := by
  rintro _ ⟨n,rfl⟩
  exact ((minpoly B x).coeff n).property

theorem minCoeffs_stable (hb : L ≤ B)
    (he : (minpoly L x).map (Subfield.inclusion hb) = minpoly B x) :
    minCoeffs B x = minCoeffs L x := by
  unfold minCoeffs
  simp only [← he,coeff_map]
  rfl

theorem sep_of_minCoeffs (hb : L ≤ B) (hs : x ∈ sep B) (hc : minCoeffs B x ⊆ L) :
    x ∈ sep L := by
  have hr : minpoly B x ∈ lifts (Subfield.inclusion hb) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    exact ⟨⟨_,hc ⟨n,rfl⟩⟩,rfl⟩
  obtain ⟨f,hf⟩ := (mem_lifts _).mp hr
  have hsep : f.Separable := (separable_map (Subfield.inclusion hb)).mp (by
    rw [hf]
    exact mem_sep.mp hs)
  apply mem_sep.mpr
  apply hsep.of_dvd
  apply minpoly.dvd
  have ha := minpoly.aeval B x
  rw [← hf,aeval_def,eval₂_map] at ha
  rw [aeval_def]
  exact ha

theorem sep_iff_minCoeffs {p : ℕ} [Fact p.Prime] [CharP E p]
    (hb : L ≤ B) (hp : Pure p L B) (hs : x ∈ sep B) :
    x ∈ sep L ↔ minCoeffs B x ⊆ L := by
  refine ⟨?_,sep_of_minCoeffs hb hs⟩
  intro h
  rw [minCoeffs_stable hb (minpoly_map_pure hb hp h)]
  exact minCoeffs_subset _ _

end Pythagorean.Faces

