import Pythagorean.FaceCoordinates

/-!
# Counting and bounding the coordinates that will be frozen
-/

noncomputable section

namespace Pythagorean.Faces

open Finset Function

variable {d s r : ℕ} {I X : Type} [Fintype I] {S : ℕ → X → Prop} {a b : X → ℤ}

theorem Grows.plus (ha : Grows S a) (hb : Grows S b) : Grows S (fun x => a x + b x) := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨e,he⟩ := hb
  refine ⟨c+e,fun N x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hc N x hx) (he N x hx))

def inCube (I : Type) [Fintype I] (C : ℕ) := fun N x => x ∈ cube I C N

theorem Grows.coordinate (C : ℕ) (i : I) : Grows (inCube I C) (fun x => x i) := by
  refine ⟨C,fun N x hx => ?_⟩
  simpa only [Nat.cast_mul] using mem_cube.mp hx i

namespace Site

abbrev Frozen (s : ℕ) (j : Fin r) (z : Fin d → Fin 3) :=
  Core d s ⊕ ({l : Fin r // l ≠ j} ⊕ (Σ i : Fin d, {l : Fin 3 // l ≠ z i}))

theorem card_others {n : ℕ} (j : Fin n) :
    Fintype.card {l : Fin n // l ≠ j} = n-1 := by
  change Fintype.card {l : Fin n // ¬ l = j} = n-1
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]

theorem frozen_card (s : ℕ) (j : Fin r) (z : Fin d → Fin 3) :
    Fintype.card (Site d s r) = Fintype.card (Frozen s j z) + Fintype.card (Variables d) := by
  simp only [Site,Frozen,ExtraVars,Variables,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,Fintype.card_fin,Fintype.card_sigma,card_others,
    Finset.sum_const,Finset.card_univ,smul_eq_mul]
  omega

def freezeVars (t : DirectionsAt (Fin d)) (j : Fin r) (z : Fin d → Fin 3)
    (x : Tuple (Site d s r)) : Tuple (Frozen s j z)
  | .inl u => base x u
  | .inr (.inl l) => step x l.val
  | .inr (.inr ⟨i,l⟩) => directionMap (t i) (vec x i) l.val

def rowVars (D e : ℤ) (v : GridIndex d) (j : Fin r) (x : Tuple (Site d s r)) :=
  (row 0 (center x + travel D v x) (last e x j)).2

theorem frozen_bound (C : ℕ) (t : DirectionsAt (Fin d)) (j : Fin r) (z : Fin d → Fin 3) :
    ∃ L, ∀ N (x : Tuple (Site d s r)), x ∈ cube _ C N → freezeVars t j z x ∈ cube _ L N := by
  apply Grows.cube_bound (S := inCube (Site d s r) C)
  rintro (u|l|⟨i,l⟩)
  · exact Grows.coordinate C (.inl u)
  · exact Grows.coordinate C (.inr (.inl l.val))
  exact Grows.sum (f := fun k x => t i l.val k * vec x i k)
    fun k => (Grows.coordinate C (.inr (.inr (i,k)))).left_mul _

theorem row_bound (C : ℕ) (D e : ℤ) (v : GridIndex d) (j : Fin r) :
    ∃ L, ∀ N (x : Tuple (Site d s r)), x ∈ cube _ C N → rowVars D e v j x ∈ cube _ L N := by
  have hc (i : Fin d) : Grows (inCube (Site d s r) C) (fun x => center x i) :=
    Grows.coordinate C (.inl (.inl (some i)))
  have ht (i : Fin d) : Grows (inCube (Site d s r) C) (fun x => travel D v x i) :=
    (Grows.sum (f := fun k x => v i k * vec x i k)
      fun k => (Grows.coordinate C (.inr (.inr (i,k)))).left_mul _).left_mul _
  apply Grows.cube_bound (S := inCube (Site d s r) C)
  rintro (_|i)
  · exact (((Grows.coordinate C (.inl (.inl none))).plus
      (Grows.coordinate C (.inr (.inl j)))).left_mul e).diff (Grows.sum hc)
  exact (hc i).plus (ht i)

end Site

end Pythagorean.Faces

