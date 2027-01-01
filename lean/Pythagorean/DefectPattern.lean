import Pythagorean.DefectDyadic

/-!
# Integer solutions of the four-term relations among the defects

For each finite list of real numbers, every additive relation of the
required form is preserved by a finite family of integral vectors
whose real span contains the list.
-/

noncomputable section

namespace Pythagorean.Deviations

open Finset
open scoped Classical

variable {I : Type} [Fintype I]

abbrev Pattern (I : Type) := Set (I × I × I × I)

def relations (v : I → ℝ) : Pattern I :=
  {t | v t.1 + v t.2.1 = v t.2.2.1 + v t.2.2.2}

def solutions (S : Pattern I) :=
  {v : I → ℝ | S ⊆ relations v ∧ ∀ i, ∃ m : ℤ, v i = m}

theorem denominators (v : I → ℚ) : ∃ D : ℕ, 0 < D ∧
    ∀ i, ∃ m : ℤ, (D:ℝ) * (v i:ℝ) = m := by
  let D := ∏ i, (v i).den
  refine ⟨D,prod_pos (fun i _ => (v i).den_pos),fun i => ?_⟩
  have hd : (v i).den ∣ D := dvd_prod_of_mem _ (mem_univ i)
  obtain ⟨k,hk⟩ := hd
  refine ⟨(v i).num * k,?_⟩
  have hne : ((v i).den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_ne_zero
  rw [hk,Rat.cast_def,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  field_simp <;> ring

theorem rational_in_span (v : I → ℚ) {S : Pattern I}
    (hs : S ⊆ relations (fun i => (v i:ℝ))) :
    (fun i => (v i:ℝ)) ∈ Submodule.span ℝ (solutions S) := by
  obtain ⟨D,hd,hv⟩ := denominators v
  let w := fun i => (v i:ℝ)
  have hw : (D:ℝ) • w ∈ solutions S := by
    refine ⟨fun t ht => ?_,hv⟩
    change (D:ℝ)*w t.1 + D*w t.2.1 = D*w t.2.2.1 + D*w t.2.2.2
    rw [← mul_add,← mul_add]
    exact congrArg ((D:ℝ)*·) (hs ht)
  have hh := (Submodule.span ℝ (solutions S)).smul_mem (D:ℝ)⁻¹ (Submodule.subset_span hw)
  rwa [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne')] at hh

theorem in_span (d : I → ℝ) : d ∈ Submodule.span ℝ (solutions (relations d)) := by
  let V := Submodule.span ℚ (Set.range d)
  letI : FiniteDimensional ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range d)
  let b := Module.finBasis ℚ V
  let a := fun i => (⟨d i,Submodule.subset_span (Set.mem_range_self i)⟩ : V)
  let v := fun j i => b.repr (a i) j
  have hs (j) : relations d ⊆ relations (fun i => (v j i:ℝ)) := by
    intro t ht
    have he : a t.1 + a t.2.1 = a t.2.2.1 + a t.2.2.2 := Subtype.ext ht
    have hh := congrArg (fun x => b.repr x j) he
    simp only [map_add,Finsupp.add_apply] at hh
    change (v j t.1:ℝ) + (v j t.2.1:ℝ) = (v j t.2.2.1:ℝ) + (v j t.2.2.2:ℝ)
    rw [← Rat.cast_add,← Rat.cast_add]
    exact congrArg (fun q : ℚ => (q:ℝ)) hh
  have he : d = ∑ j, (b j).val • (fun i => (v j i:ℝ)) := by
    funext i
    have ht := congrArg (fun x : V => (x:ℝ)) (b.sum_repr (a i))
    simp only [Submodule.coe_sum,Submodule.coe_smul,Rat.smul_def] at ht
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,v]
    refine ht.symm.trans (sum_congr rfl fun j _ => ?_)
    exact mul_comm _ _
  refine Eq.mpr (congrArg (fun z => z ∈ Submodule.span ℝ (solutions (relations d))) he) ?_
  exact Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (rational_in_span (v j) (hs j)))

end Pythagorean.Deviations

