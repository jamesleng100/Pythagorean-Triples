import Pythagorean.Packing
import Pythagorean.SeparatedReal
import Pythagorean.WrapBound
import Pythagorean.Homogenize

/-!
# A real additive function bounded on a positive event must vanish
-/

noncomputable section

namespace Pythagorean.CompactTest

open Labels CompactCharacters Set

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}
  {r : Param → D} {E : Set Param} {C : ℝ}

theorem real_hom (h : CompactTest u P r) (he : ¬ Rare u P E)
    (U : D → ℝ) (hU : ∀ q r, U (q*r) = U q + U r)
    (hc : 0 ≤ C) (hb : ∀ p ∈ E, |U (r p)| ≤ C) (q : D) : U q = 0 := by
  classical
  by_contra hn
  obtain ⟨n,h₀,ho⟩ := h.overlap he
  obtain ⟨a,ha⟩ := separated_real hU hn hc n
  let W := (∑ i, |U (a i)|) + C
  have hw (i) (x : ℝ) (hx : |x| ≤ C) : |U (a i) + x| ≤ W :=
    (abs_add_le _ _).trans (add_le_add
      (Finset.single_le_sum (fun j _ => abs_nonneg (U (a j))) (Finset.mem_univ i)) hx)
  let η := real_character W U hU
  let B := scale W '' Icc (-C) C
  have hB : IsClosed B := (isCompact_Icc.image (continuous_scale W)).isClosed
  have hs : E ⊆ (η ∘ r) ⁻¹' B := fun p hp => ⟨_,abs_le.mp (hb p hp),rfl⟩
  obtain ⟨i,j,hij,x,⟨y,hy,hey⟩,⟨z,hz,hez⟩⟩ := ho η B hB hs a
  have h₁ := abs_le.mpr hy
  have h₂ := abs_le.mpr hz
  apply ha i j hij z y h₂ h₁
  apply scale_injective (hw i z h₂) (hw j y h₁)
  rw [scale_add,scale_add,hey,hez]
  change η (a i) * (η (a j) * x) = η (a j) * (η (a i) * x)
  exact mul_left_comm _ _ _

theorem real_defect (h : CompactTest u P r) (he : ¬ Rare u P E)
    (f : D → ℝ) (hc : 0 ≤ C) (hd : ∀ q j, |f (q*j) - f q - f j| ≤ C)
    (b : ℝ) (hb : ∀ p ∈ E, f (r p) = b) : ∀ q, |f q| ≤ C := by
  obtain ⟨U,hU,hh⟩ := homogenize hc hd
  have h₀ (p) (hp : p ∈ E) : |U (r p)| ≤ C + |b| := by
    have ht := abs_add_le (U (r p)-f (r p)) (f (r p))
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add (hh _) (by rw [hb p hp]))
  intro q
  have ht := hh q
  rwa [h.real_hom he U hU (by positivity) h₀ q,zero_sub,abs_neg] at ht

end Pythagorean.CompactTest
