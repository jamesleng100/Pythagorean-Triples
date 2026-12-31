import Pythagorean.Atoms

/-!
# Finiteness via the integer coordinates of a finitely generated group
-/

noncomputable section

namespace Pythagorean.Labels

open Set
open Multiplicative

variable {G I : Type} [CommGroup G]

theorem finite_of_integer_coordinates [Group.FG G] (γ : I → G)
    (h : ∀ χ : G →* Multiplicative ℤ, (range fun i => χ (γ i)).Finite) :
    (range γ).Finite := by
  classical
  obtain ⟨A,B,_,_,p,hp,e,⟨φ⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let H := fun a => Multiplicative (ZMod (p a ^ e a))
  have : ∀ a, NeZero (p a ^ e a) := fun a => ⟨pow_ne_zero _ (hp a).ne_zero⟩
  have : Finite (∀ a, H a) := by unfold H; infer_instance
  let χ := fun b : B => (show G →* Multiplicative ℤ from {
    toFun g := (φ g).1 b
    map_one' := by rw [map_one]; rfl
    map_mul' g j := by rw [map_mul]; rfl
  })
  let V := fun b => range fun i => χ b (γ i)
  have : ∀ b, Finite (V b) := fun b => (h (χ b)).to_subtype
  let f := fun y : (∀ b, V b) × (∀ a, H a) => φ.symm ((fun b => (y.1 b).val),y.2)
  apply (finite_range f).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨(fun b => ⟨_,⟨i,rfl⟩⟩,(φ (γ i)).2),φ.symm_apply_apply _⟩

def toReal (x : Multiplicative ℤ) : ℝ := (x.toAdd : ℝ)

theorem toReal_mul (x y : Multiplicative ℤ) : toReal (x*y) = toReal x + toReal y := by
  simp [toReal]

theorem FiniteDefect.real_bound {γ : D → Multiplicative ℤ} (hd : FiniteDefect γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q r, |toReal (γ (q*r)) - toReal (γ q) - toReal (γ r)| ≤ C := by
  obtain ⟨B,hB⟩ := hd
  refine ⟨∑ b ∈ B, |toReal b|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro q r
  obtain ⟨b,hb,he⟩ := hB q r
  rw [he,toReal_mul,toReal_mul,show toReal (γ q) + toReal (γ r) + toReal b -
    toReal (γ q) - toReal (γ r) = toReal b by ring]
  exact Finset.single_le_sum (fun i _ => abs_nonneg (toReal i)) hb

theorem finite_of_int_bound {γ : I → Multiplicative ℤ} {C : ℝ}
    (h : ∀ i, |toReal (γ i)| ≤ C) : (range γ).Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt C
  apply ((finite_Icc (-(N:ℤ)) N).image Multiplicative.ofAdd).subset
  rintro _ ⟨i,rfl⟩
  refine ⟨(γ i).toAdd,?_,rfl⟩
  have hh : |((γ i).toAdd : ℝ)| ≤ (N:ℝ) := (h i).trans hN.le
  exact abs_le.mp (by exact_mod_cast hh)

end Pythagorean.Labels
