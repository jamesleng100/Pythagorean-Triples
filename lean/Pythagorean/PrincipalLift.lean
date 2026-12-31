import Pythagorean.PrincipalLimit

/-!
# Realizing the limiting finite group in each sample

Use a fixed representative of each element. A finite multiplication
table and all the non-equalities hold simultaneously on a large set.
-/

noncomputable section

namespace Pythagorean.Principal

open Filter
open scoped Classical

variable {ι : Type} (P : Ultrafilter ι) (H : ι → Subgroup D)

theorem limit_eventually (x y : D) :
    limitMap P H x = limitMap P H y ↔
    ∀ᶠ i in (P : Filter ι), QuotientGroup.mk' (H i) x = QuotientGroup.mk' (H i) y := by
  rw [limit_same]
  exact eventually_congr (Eventually.of_forall fun i => by
    rw [← div_eq_one,← map_div]
    exact (QuotientGroup.eq_one_iff _).symm)

theorem lift_finite_group (F : Subgroup (D ⧸ limitGroup P H)) [Finite F] :
    ∃ f : ∀ i, F →* (D ⧸ H i), (∀ᶠ i in (P : Filter ι), Function.Injective (f i)) ∧
      ∀ q : D, ∀ y : F, limitMap P H q = y.val →
        ∀ᶠ i in (P : Filter ι), QuotientGroup.mk' (H i) q = f i y := by
  choose u hu using fun x : F => QuotientGroup.mk'_surjective (limitGroup P H) x.val
  change ∀ x : F, limitMap P H (u x) = x.val at hu
  let v := fun i x => QuotientGroup.mk' (H i) (u x)
  have hm : ∀ᶠ i in (P : Filter ι), ∀ x y, v i (x*y) = v i x * v i y := by
    rw [eventually_all]
    intro x
    rw [eventually_all]
    intro y
    have hh := (limit_eventually P H (u (x*y)) (u x * u y)).mp
      (by rw [hu,map_mul,hu,hu]; rfl)
    exact hh.mono fun i hi => by rw [map_mul] at hi; exact hi
  have hi : ∀ᶠ i in (P : Filter ι), Function.Injective (v i) := by
    have hh : ∀ x y, ∀ᶠ i in (P : Filter ι), v i x = v i y → x = y := by
      intro x y
      by_cases he : x = y
      · exact Eventually.of_forall fun _ _ => he
      have hn : ¬ ∀ᶠ i in (P : Filter ι), v i x = v i y := by
        intro h
        have ht := (limit_eventually P H _ _).mpr h
        rw [hu,hu] at ht
        exact he (Subtype.ext ht)
      have hn' : ∀ᶠ i in (P : Filter ι), v i x ≠ v i y := by
        exact Ultrafilter.compl_mem_iff_notMem.mpr hn
      exact hn'.mono fun _ h h' => (h h').elim
    filter_upwards [eventually_all.mpr (fun x => eventually_all.mpr (hh x))] with i h
    exact fun _ _ he => h _ _ he
  have hex (i : ι) : ∃ f : F →* (D ⧸ H i), (∀ x y, v i (x*y) = v i x * v i y) →
      ∀ x, f x = v i x := by
    by_cases h : ∀ x y, v i (x*y) = v i x * v i y
    · exact ⟨{ toFun := v i, map_mul' := h, map_one' := by
                have ho := h 1 1
                rw [one_mul] at ho
                exact (mul_left_cancel ((mul_one _).trans ho)).symm },fun _ _ => rfl⟩
    exact ⟨1,fun h' => (h h').elim⟩
  choose f hf using hex
  refine ⟨f,?_,fun q y hy => ?_⟩
  · filter_upwards [hm,hi] with i hm' hi'
    exact fun a b h => hi' (by rw [← hf i hm' a,← hf i hm' b,h])
  filter_upwards [hm,(limit_eventually P H q (u y)).mp (hy.trans (hu y).symm)] with i hm' he
  exact he.trans (hf i hm' y).symm

end Pythagorean.Principal

