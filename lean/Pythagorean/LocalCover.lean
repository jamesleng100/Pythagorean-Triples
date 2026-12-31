import Pythagorean.LocalCells
import Pythagorean.DefectRange

/-!
# Finite images on logarithmic intervals in finitely many congruence classes
-/

noncomputable section

namespace Pythagorean.Local

open Set Labels Filter

abbrev Classes (d : ℕ) := D ⧸ modulus d
abbrev coset (d : ℕ) : D →* Classes d := QuotientGroup.mk' (modulus d)

variable {G : Type} [CommGroup G] {f : D → G} {d : ℕ} {δ : ℝ} {A : Set D}

theorem coset_eq {x y : D} : coset d x = coset d y ↔ x/y ∈ modulus d := by
  rw [← div_eq_one,← map_div]
  exact QuotientGroup.eq_one_iff _

theorem cover_small (hf : FiniteDefect f) (hb : (f '' cell d δ).Finite)
    (h : ∀ x ∈ A, ∀ y ∈ A, x/y ∈ cell d δ) : (f '' A).Finite := by
  by_cases he : A.Nonempty
  · obtain ⟨y,hy⟩ := he
    obtain ⟨B,hB⟩ := hf
    have hh := hb.image2 (fun u e => u * f y * e) B.finite_toSet
    apply hh.subset
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨e,he,ht⟩ := hB (x/y) y
    rw [div_mul_cancel] at ht
    exact ⟨_,⟨x/y,h x hx y hy,rfl⟩,e,he,ht.symm⟩
  rw [not_nonempty_iff_eq_empty.mp he,image_empty]
  exact finite_empty

def slice (d : ℕ) (C : Set (Classes d)) (M : ℝ) :=
  {q | coset d q ∈ C ∧ arch q ∈ Icc (-M) M}

theorem finite_on_slice (hf : FiniteDefect f) (hb : (f '' cell d δ).Finite)
    (hδ : 0 < δ) {C : Set (Classes d)} (hc : C.Finite) (M : ℝ) :
    (f '' slice d C M).Finite := by
  obtain ⟨s,_,hs,hs'⟩ := finite_cover_balls_of_compact
    (show IsCompact (Icc (-M) M) from isCompact_Icc) (half_pos hδ)
  let B := fun c z => {q | coset d q = c ∧ dist (arch q) z < δ/2}
  have h (c z) : (f '' B c z).Finite := by
    apply cover_small hf hb
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    refine ⟨coset_eq.mp (hx.trans hy.symm),?_⟩
    rw [arch_div,← Real.dist_eq]
    exact (dist_triangle_right _ _ z).trans_lt ((add_lt_add hx' hy').trans_eq (add_halves _))
  refine (hc.biUnion (t := fun c => ⋃ z ∈ s, f '' B c z)
    (fun c _ => hs.biUnion (fun z _ => h c z))).subset ?_
  rintro _ ⟨q,⟨hq,hq'⟩,rfl⟩
  obtain ⟨z,hz,hm⟩ := mem_iUnion₂.mp (hs' hq')
  exact mem_iUnion₂.mpr ⟨_,hq,mem_iUnion₂.mpr ⟨z,hz,⟨q,⟨rfl,hm⟩,rfl⟩⟩⟩

end Pythagorean.Local

