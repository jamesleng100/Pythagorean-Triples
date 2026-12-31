import Pythagorean.LocalSequence
import Pythagorean.LocalClasses
import Pythagorean.ShapesNear

/-!
# Controlling a correction term on one rectangle mixture

There is a fixed finite list for the second ratio. The list for
the first ratio may depend on all four outer parameters.
-/

noncomputable section

namespace Pythagorean.Local

open Set Sieve Filter Successive Labels

variable {G : Type} [CommGroup G] {g : D → G}

omit [CommGroup G] in
theorem FiniteNear.second (h : FiniteNear g) :
    ∃ B : Set G, B.Finite ∧ ∀ᶠ i in five, ∀ p ∈ (weights i).shapes, g (legTwo p) ∈ B := by
  obtain ⟨B,hB,he⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [local_on_support (A := {q | g q ∈ B}) he] with i hi p hp
  exact (hi p hp).1

omit [CommGroup G] in
theorem FiniteNear.cell_image (h : FiniteNear g) :
    ∃ d : ℕ, 0 < d ∧ ∃ δ : ℝ, 0 < δ ∧ (g '' cell d δ).Finite := by
  obtain ⟨B,hB,he⟩ := h
  have ha : {q | g q ∈ B} ∈ near := he
  obtain ⟨d,hd,δ,hδ,ht⟩ := ha
  exact ⟨d,hd,δ,hδ,hB.subset (image_subset_iff.mpr ht)⟩

theorem FiniteNear.first_box (h : FiniteNear g) (hf : FiniteDefect g) :
    ∃ d : ℕ, ∀ l r k y : ℕ, d ≤ r → ∃ C : Set G, C.Finite ∧
      ∀ n p, p ∈ (weights (l,r,k,y,n)).shapes → g (legOne p) ∈ C := by
  classical
  obtain ⟨d,hd,δ,hδ,hh⟩ := h.cell_image
  refine ⟨d,?_⟩
  intro l r k y hr
  let s := levels r k y
  let w := fun i : Angle l × s.Draw => s.grid i.2 (offset l i.1) (l+1) (ordered l i.1)
  have hy : d ≤ s.Y := by change d ≤ r+9+k+y; omega
  have hs (i : Angle l × s.Draw) : ∃ C : Set G, C.Finite ∧
      ∀ {N} (x : Grid.Square N), g (legOne ((w i).shape x)) ∈ C := by
    obtain ⟨C,hC,ht⟩ := grid_classes hd s hy i.2 (ordered l i.1)
    have hm : 0 < (w i).size := by unfold Grid.size; omega
    refine ⟨_,finite_on_slice hf hh hδ hC (Real.log (w i).size),fun x => ?_⟩
    exact ⟨_,⟨ht x,arch_bounds hm (upper_size (g := w i) (Nat.succ_pos l) x)⟩,rfl⟩
  choose C hC he using hs
  refine ⟨_,finite_iUnion hC,?_⟩
  intro n p hp
  obtain ⟨⟨j,x⟩,_,rfl⟩ := Finset.mem_image.mp hp
  exact mem_iUnion.mpr ⟨j,he j x⟩

theorem local_ratio_defect (hf : FiniteDefect g) (η : D →* G) :
    FiniteDefect (fun q => g q / η q) := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨B,fun q r => ?_⟩
  obtain ⟨b,hb,he⟩ := hB q r
  refine ⟨b,hb,?_⟩
  dsimp only
  rw [he,map_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

end Pythagorean.Local

