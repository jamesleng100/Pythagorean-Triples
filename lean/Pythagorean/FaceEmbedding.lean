import Pythagorean.FaceProjection
import Pythagorean.FaceBounds
import Pythagorean.RotationBox

/-!
# Five free coordinates and an injection with controlled size
-/

noncomputable section

namespace Pythagorean.Faces

open Gaussian Finset

variable (L : Eight → Lattice)

def domain {I : Type} (N : ℕ) (w : Lattice × (I → ℤ)) :=
  w.1 ∈ box N ∧ ∀ j, |w.2 j| ≤ (N:ℤ)

theorem grow_x : Grows (domain (I := Fin 5)) (fun w => w.1.1) := by
  refine ⟨1,fun N w hw => ?_⟩
  rw [one_mul,abs_le]
  exact mem_Icc.mp (mem_product.mp hw.1).1

theorem grow_y : Grows (domain (I := Fin 5)) (fun w => w.1.2) := by
  refine ⟨1,fun N w hw => ?_⟩
  rw [one_mul,abs_le]
  exact mem_Icc.mp (mem_product.mp hw.1).2

theorem grow_tail (j : Fin 5) : Grows (domain (I := Fin 5)) (fun w => w.2 j) :=
  ⟨1,fun _ _ hw => by rw [one_mul]; exact hw.2 j⟩

theorem grow_linear (π : Fin 5 → ℤ) :
    Grows (domain (I := Fin 5)) (fun w => ∑ j, w.2 j * π j) :=
  by
    refine ⟨∑ j, |π j|,fun N w hw => ?_⟩
    rw [sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hw.2 j) (abs_nonneg _)

theorem growth_split {X I : Type} [Fintype I] {S : ℕ → X → Prop} {f : X → Tuple (Bool ⊕ I)}
    (a b : X → ℤ) (c : I → X → ℤ) (ha : Grows S a) (hb : Grows S b)
    (hc : ∀ i, Grows S (c i)) (h₁ : ∀ w, f w (.inl false) = a w)
    (h₂ : ∀ w, f w (.inl true) = b w) (h₃ : ∀ i w, f w (.inr i) = c i w) :
    ∃ C : ℕ, ∀ N w, S N w → f w ∈ cube (Bool ⊕ I) C N := by
  apply Grows.cube_bound
  rintro (b|j)
  · cases b
    · exact (funext h₁).symm ▸ ha
    exact (funext h₂).symm ▸ hb
  exact (funext (h₃ j)).symm ▸ hc j

theorem encode_bound :
    ∃ C : ℕ, ∀ N w, domain N w → encode L w.1 w.2 ∈ cube Axes C N := by
  have ha := grow_x.diff (grow_linear fun j => (direction L (.inr j)).1)
  have hb := grow_y.diff (grow_linear fun j => (direction L (.inr j)).2)
  exact growth_split (f := fun w : Lattice × Aux => encode L w.1 w.2) _ _ _
    ((ha.right_mul (direction L right).2).diff (hb.right_mul (direction L right).1))
    ((hb.left_mul (direction L left).1).diff (ha.left_mul (direction L left).2))
    (fun j => (grow_tail j).left_mul (index L))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

theorem encode_injective (h : Separate L) :
    Function.Injective (fun w : Lattice × Aux => encode L w.1 w.2) := by
  have hd : index L ≠ 0 := basis_det L h
  rintro ⟨x,a⟩ ⟨y,b⟩ he
  change encode L x a = encode L y b at he
  have hh := congrArg (project L) he
  rw [reconstruct,reconstruct] at hh
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
  refine Prod.ext (Prod.ext (mul_left_cancel₀ hd h₁) (mul_left_cancel₀ hd h₂)) ?_
  exact funext fun j => mul_left_cancel₀ hd (congrFun he (.inr j))

abbrev Extra (N : ℕ) := Fin 5 → Fin (N+1)

def extend {N : ℕ} (a : Extra N) : Aux := fun i => (a i).val

def lift {N : ℕ} (w : Lattice × Extra N) := encode L w.1 (extend w.2)

theorem lift_injective (h : Separate L) (N : ℕ) : Function.Injective (@lift L N) := by
  intro x y he
  have hu : (x.1,extend x.2) = (y.1,extend y.2) := encode_injective L h he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hu
  exact Prod.ext h₁ (funext fun i => Fin.ext (Int.ofNat_injective (congrFun h₂ i)))

theorem lift_bound :
    ∃ C : ℕ, ∀ N (w : Lattice × Extra N), w.1 ∈ box N → lift L w ∈ cube Axes C N := by
  obtain ⟨C,hC⟩ := encode_bound L
  refine ⟨C,fun N w hw => hC N (w.1,extend w.2) ⟨hw,?_⟩⟩
  intro j
  change |((w.2 j).val:ℤ)| ≤ N
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ (w.2 j).isLt

end Pythagorean.Faces

