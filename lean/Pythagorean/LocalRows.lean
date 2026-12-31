import Pythagorean.LocalSamples
import Pythagorean.FieldLines
import Pythagorean.RareSupport

/-!
# Removing a locally finite correction before testing a scalar equation
-/

noncomputable section

namespace Pythagorean.Local

open Set Sieve Gaussian Filter Successive Labels Commuting

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {f : D → Kˣ} {η : D →* Kˣ}
  {a b c : K} {E : Set Param}

def portion (g : D → Kˣ) (E : Set Param) (j k : Kˣ) :=
  {x | x ∈ E ∧ g (legOne x) = j ∧ g (legTwo x) = k}

theorem portion_row (h : Row f E a b c) (j k : Kˣ) :
    Row η (portion (fun q => f q / η q) E j k) (a*j) (b*k) c := by
  rintro x ⟨hx,rfl,rfl⟩
  simp only [mul_assoc,lhs,rhs,← Units.val_mul,div_mul_cancel]
  exact h x hx

theorem finite_values_of_lines [Algebra (ZMod p) K] [IsAlgClosed K] {P : Ultrafilter Five}
    (hp : (P : Filter Five) ≤ five) (hl : FieldLines p)
    (h : Row f E a b c) (ha : a ≠ 0) (hb : b ≠ 0) (he : ¬ Rare weights P E)
    (hf : FiniteDefect f) (hg : FiniteNear (fun q => f q / η q)) :
    FinitePrimeValues η := by
  classical
  by_contra hn
  obtain ⟨B,hB,ht⟩ := hg.second
  obtain ⟨d,hd⟩ := hg.first_box (local_ratio_defect hf η)
  let g := fun q => f q / η q
  apply he
  refine Rare.refine ?_ hp
  apply Rare.curry_limits
  filter_upwards [eventually_curry_iff.mp ht] with l hl'
  apply Rare.curry_limits
  filter_upwards [eventually_curry_iff.mp hl',eventually_ge_atTop d] with r hr hr'
  apply Rare.curry_limits
  filter_upwards [eventually_curry_iff.mp hr] with k hk
  apply Rare.curry_limits
  filter_upwards [eventually_curry_iff.mp hk] with y hy
  obtain ⟨C,hC,hc⟩ := hd l r k y hr'
  have hh (j v : Kˣ) : Rare (fun n => weights (l,r,k,y,n)) atTop (portion g E j v) :=
    negligible_row (fixed_box l r k y).respects hl hn
      (mul_ne_zero ha j.ne_zero) (mul_ne_zero hb v.ne_zero) (portion_row (η := η) h j v)
  have hu : Rare (fun n => weights (l,r,k,y,n)) atTop
      (⋃ j ∈ hC.toFinset, ⋃ k ∈ hB.toFinset, portion g E j k) :=
    Rare.finiteUnion fun j _ => Rare.finiteUnion fun k _ => hh j k
  apply hu.of_support
  filter_upwards [hy] with n hn' x hx hE
  exact mem_iUnion₂.mpr ⟨_,hC.mem_toFinset.mpr (hc n x hx),
    mem_iUnion₂.mpr ⟨_,hB.mem_toFinset.mpr (hn' x hx),hE,rfl,rfl⟩⟩

end Pythagorean.Local

