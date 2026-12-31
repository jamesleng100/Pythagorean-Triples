import Pythagorean.OrdinaryPart
import Pythagorean.ResidueChoice

/-!
# Separating the two normalizations without a decomposition of the ring
-/

noncomputable section

namespace Pythagorean.Commuting

open Set

variable {K R M : Type} [Field K] [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
  {g : D → Rˣ} {w : D →* Kˣ} {I J L : Ideal R} {x : M}
  {b : Places I → Prop} [DecidablePred b]

theorem forward {q r : D} (h : reduced J g q = reduced J g r) (hle : J ≤ L) :
    reduced L g q = reduced L g r := by
  apply Units.ext
  change Ideal.Quotient.mk L (g q : R) = Ideal.Quotient.mk L (g r : R)
  exact Ideal.Quotient.eq.mpr (hle (Ideal.Quotient.eq.mp (congrArg Units.val h)))

theorem mixed_separation {q r : D} (hw : ∀ j, b j → SquareLaw w)
    (h : profile I g w b q = profile I g w b r)
    (hne : q ≠ r) (j : Places I) (hL : L.IsPrime) (hle : j.val ≤ L)
    (ha : (g q : R) - g r ∈ L) : ¬ b j := by
  let _ : L.IsPrime := hL
  intro hj
  have he : reduced j.val (deform g w) q = reduced j.val (deform g w) r := by
    simpa only [profile,if_pos hj] using congrFun h j
  have hk := forward he hle
  have hg : residue L (g q) = residue L (g r) := Units.ext (Ideal.Quotient.eq.mpr ha)
  unfold reduced deform at hk
  rw [map_div,map_div,reduce_scalar,reduce_scalar,hg] at hk
  have hh : scalar (R ⧸ L) w q = scalar (R ⧸ L) w r := by
    rw [div_eq_mul_inv,div_eq_mul_inv] at hk
    exact inv_injective (mul_left_cancel hk)
  exact hne ((hw j hj).separate (Units.ext
    ((algebraMap K (R ⧸ L)).injective (congrArg Units.val hh))))

theorem ordinary_multiple (hx : Common I x) (hw : ∀ j, b j → SquareLaw w)
    (hf : (range (profile I g w b)).Finite) (j : Places I) (hj : ¬ b j) :
    ∃ d : R, d • x ≠ 0 ∧ ∀ L ∈ (ann R (d • x)).minimalPrimes,
      ∃ i : Places I, ¬ b i ∧ i.val ≤ L := by
  obtain ⟨q,r,h,hn⟩ := choose_distinct _ hf
  have hh : reduced j.val g q = reduced j.val g r := by
    simpa only [profile,if_neg hj] using congrFun h j
  have ha : (g q : R) - g r ∈ j.val := Ideal.Quotient.eq.mp (congrArg Units.val hh)
  obtain ⟨d,hd,hd'⟩ := scale_at hx j.property ha
  refine ⟨d,hd,fun L hL => ?_⟩
  let _ : L.IsPrime := hL.1.1
  obtain ⟨J,hJ,hle⟩ := Ideal.exists_minimalPrimes_le ((restrict_ann hx d).trans hL.1.2)
  exact ⟨⟨J,hJ⟩,mixed_separation hw h hn _ hL.1.1 hle (hd' L hL),hle⟩

end Pythagorean.Commuting

