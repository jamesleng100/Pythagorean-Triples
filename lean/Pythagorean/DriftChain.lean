import Pythagorean.CubePeel

/-!
# Slices of the retained strips are intervals on each residue class
-/

noncomputable section

namespace Pythagorean.Drift

open Cube Gaussian Finset
open scoped Classical

def Mid (x y z : ℤ) := (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x)

def Chain (H : ℕ) (P : ℤ → Prop) :=
  ∀ x y z : ℤ, P x → P z → Mid x y z → (x:ZMod H) = (y:ZMod H) → P y

variable {H Q N b : ℕ} {P S : ℤ → Prop} {a : Lattice} {x y z : ℤ}

theorem Chain.and (h : Chain H P) (g : Chain H S) : Chain H (fun x => P x ∧ S x) :=
  fun x y z hx hz hm he => ⟨h x y z hx.1 hz.1 hm he,g x y z hx.2 hz.2 hm he⟩

theorem Chain.multiple (h : Chain H P) (hd : H ∣ Q) : Chain Q P := by
  intro x y z hx hz hm he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  exact h x y z hx hz hm ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    ((show (H:ℤ) ∣ Q by exact_mod_cast hd).trans he))

theorem line_mid (a : Lattice) (t : ℤ) (h : Mid x y z) :
    Mid (dot a (x,t)) (dot a (y,t)) (dot a (z,t)) := by
  simp only [Mid,dot,add_le_add_iff_right]
  rcases le_total 0 a.1 with hu|hu <;> rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl ⟨mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₂ hu⟩
  · exact Or.inr ⟨mul_le_mul_of_nonneg_left h₁ hu,mul_le_mul_of_nonneg_left h₂ hu⟩
  · exact Or.inr ⟨mul_le_mul_of_nonpos_left h₂ hu,mul_le_mul_of_nonpos_left h₁ hu⟩
  exact Or.inl ⟨mul_le_mul_of_nonpos_left h₂ hu,mul_le_mul_of_nonpos_left h₁ hu⟩

theorem Chain.line (h : Chain H P) (a : Lattice) (t : ℤ) :
    Chain H (fun x => P (dot a (x,t))) := by
  intro x y z hx hz hm he
  exact h _ _ _ hx hz (line_mid a t hm) (by simp [dot,he])

theorem Chain.interval (H : ℕ) (a b : ℤ) : Chain H (fun x => a ≤ x ∧ x ≤ b) := by
  intro x y z hx hz hm _
  unfold Mid at hm
  omega

theorem Chain.modulus (a : ZMod H) : Chain H (fun x => (x:ZMod H) = a) :=
  fun _ _ _ hx _ _ he => he.symm.trans hx

theorem tag_between {x y z : ℕ} (h : (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x))
    (he : tag N b x = tag N b z) : tag N b y = tag N b x := by
  have hm : Monotone (tag N b) := fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact le_antisymm ((hm h₂).trans_eq he.symm) (hm h₁)
  exact le_antisymm (hm h₂) (he.trans_le (hm h₁))

theorem strip_chain (a : Lattice) (N : ℕ) (r : Cells Q b) : Chain Q (strip a N r) := by
  intro x y z hx hz hm he
  obtain ⟨hx,hxr,hxt⟩ := mem_filter.mp hx
  obtain ⟨hz,_,hzt⟩ := mem_filter.mp hz
  rw [mem_Icc] at hx hz
  have ht : (offset a N x ≤ offset a N y ∧ offset a N y ≤ offset a N z) ∨
      (offset a N z ≤ offset a N y ∧ offset a N y ≤ offset a N x) := by
    unfold Mid at hm
    unfold offset
    omega
  have hy : 1 ≤ offset a N y ∧ offset a N y ≤ diameter a N := by omega
  refine mem_filter.mpr ⟨mem_Icc.mpr hy,?_,(tag_between ht (hxt.trans hzt.symm)).trans hxt⟩
  refine Eq.trans ?_ hxr
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have h₁ : (offset a N x:ℤ) = (size a:ℤ)*N+1-x := by unfold offset at *; omega
  have h₂ : (offset a N y:ℤ) = (size a:ℤ)*N+1-y := by unfold offset at *; omega
  rw [← Int.cast_natCast (offset a N x),← Int.cast_natCast (offset a N y),h₁,h₂,Int.cast_sub,Int.cast_sub,he]

theorem narrow_chain (hu : Narrow a N H P) : Chain H P := by
  obtain ⟨_,_,r,hq,rfl⟩ := hu
  exact (strip_chain _ _ r).multiple hq

end Pythagorean.Drift

