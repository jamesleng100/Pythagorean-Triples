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

def domain (N : ℕ) (w : Lattice × Aux) :=
  w.1 ∈ box N ∧ ∀ j, |w.2 j| ≤ (N:ℤ)

theorem axis_bound (f : Lattice × Aux → Tuple Axes) (U V : Lattice)
    (W : Fin 5 → Lattice) (d : ℤ)
    (h₁ : ∀ w, f w (.inl false) =
      (w.1.1 - ∑ j, w.2 j * (W j).1) * V.2 - (w.1.2 - ∑ j, w.2 j * (W j).2) * V.1)
    (h₂ : ∀ w, f w (.inl true) =
      U.1 * (w.1.2 - ∑ j, w.2 j * (W j).2) - U.2 * (w.1.1 - ∑ j, w.2 j * (W j).1))
    (h₃ : ∀ w j, f w (.inr j) = d * w.2 j) :
    ∃ C : ℕ, ∀ N w, domain N w → f w ∈ cube Axes C N := by
  have hx : Grows domain (fun w => w.1.1) := by
    refine ⟨1,fun N w hw => ?_⟩
    rw [one_mul,abs_le]
    exact mem_Icc.mp (mem_product.mp hw.1).1
  have hy : Grows domain (fun w => w.1.2) := by
    refine ⟨1,fun N w hw => ?_⟩
    rw [one_mul,abs_le]
    exact mem_Icc.mp (mem_product.mp hw.1).2
  have hv (j : Fin 5) : Grows domain (fun w => w.2 j) :=
    ⟨1,fun _ _ hw => by rw [one_mul]; exact hw.2 j⟩
  have hu (π : Lattice → ℤ) :
      Grows domain (fun w => ∑ j, w.2 j * π (W j)) :=
    Grows.sum (f := fun j w => w.2 j * π (W j))
      (fun j => (hv j).right_mul _)
  have ha := hx.diff (hu Prod.fst)
  have hb := hy.diff (hu Prod.snd)
  apply Grows.cube_bound (S := domain) (f := f)
  rintro (b|j)
  · cases b
    · simp only [h₁]
      exact (ha.right_mul V.2).diff (hb.right_mul V.1)
    simp only [h₂]
    exact (hb.left_mul U.1).diff (ha.left_mul U.2)
  simp only [h₃]
  exact (hv j).left_mul d

theorem encode_bound :
    ∃ C : ℕ, ∀ N w, domain N w → encode L w.1 w.2 ∈ cube Axes C N :=
  axis_bound (fun w => encode L w.1 w.2) (direction L left) (direction L right)
    (fun j => direction L (.inr j)) (index L)
    (fun w => rfl) (fun w => rfl) (fun w j => rfl)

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

