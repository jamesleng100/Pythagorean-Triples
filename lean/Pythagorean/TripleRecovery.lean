import Pythagorean.SmallRank

/-!
# Three translates on a finite abelian group

Distinct first shifts, second shifts and ratios give disjoint
recovery pairs at every position of the three lists.
-/

noncomputable section

namespace Pythagorean.Recovery

open Set Module Submodule

variable {L J K V : Type} [CommGroup L] [Field K] [AddCommGroup V] [Module K V]
  {a b : J → L}

abbrev Index (L : Type) := L ⊕ L ⊕ L

def value (u v w : L → V) : Index L → V :=
  Sum.elim u (Sum.elim v w)

def left (a b : J → L) : Index L → J → Index L
  | .inl x, i => .inr (.inl (x / a i * b i))
  | .inr (.inl x), i => .inl (x / b i * a i)
  | .inr (.inr x), i => .inl (x * a i)

def right (a b : J → L) : Index L → J → Index L
  | .inl x, i => .inr (.inr (x / a i))
  | .inr (.inl x), i => .inr (.inr (x / b i))
  | .inr (.inr x), i => .inr (.inl (x * b i))

structure Separated (a b : J → L) : Prop where
  first : Function.Injective a
  second : Function.Injective b
  ratio : Function.Injective (fun i => a i / b i)

theorem Separated.matching (h : Separated a b) (k : Index L) :
    Matching (left a b k) (right a b k) := by
  rcases k with x | x | x
  · constructor
    · intro i j he
      have hi : x / a i * b i = x / a j * b j := Sum.inl.inj (Sum.inr.inj he)
      have e : x / (a i / b i) = x / (a j / b j) := by
        simpa only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_assoc,mul_comm,mul_left_comm] using hi
      exact h.ratio (div_right_inj.mp e)
    · intro i j he
      exact h.first (div_right_inj.mp (Sum.inr.inj (Sum.inr.inj he)))
    · intro i j
      simp [left,right]
  · constructor
    · intro i j he
      have hi : x / b i * a i = x / b j * a j := Sum.inl.inj he
      have e : x * (a i / b i) = x * (a j / b j) := by
        simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hi
      exact h.ratio (mul_left_cancel e)
    · intro i j he
      exact h.second (div_right_inj.mp (Sum.inr.inj (Sum.inr.inj he)))
    · intro i j
      simp [left,right]
  · constructor
    · intro i j he
      exact h.first (mul_left_cancel (Sum.inl.inj he))
    · intro i j he
      exact h.second (mul_left_cancel (Sum.inl.inj (Sum.inr.inj he)))
    · intro i j
      simp [left,right]

def ThreeWay (K : Type) [Field K] [Module K V] (x y z : V) : Prop :=
  ∀ W : Submodule K V, (y ∈ W → z ∈ W → x ∈ W) ∧
    (x ∈ W → z ∈ W → y ∈ W) ∧ (x ∈ W → y ∈ W → z ∈ W)

theorem recovers_three {u v w : L → V}
    (h : ∀ i x, ThreeWay K (u (x * a i)) (v (x * b i)) (w x)) :
    Recovers K (value u v w) (left a b) (right a b) := by
  rintro (x | x | x) i W
  · have he := (h i (x / a i) W).1
    rw [div_mul_cancel] at he
    exact he
  · have he := (h i (x / b i) W).2.1
    rw [div_mul_cancel] at he
    exact he
  · exact (h i x W).2.2

theorem Separated.rank [Fintype L] [Fintype J] (hs : Separated a b) {u v w : L → V}
    (h : ∀ i x, ThreeWay K (u (x * a i)) (v (x * b i)) (w x))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (finrank K (span K (range (value u v w))) : ℝ) ≤
      3 * (Fintype.card L : ℝ) * (t + (1-t^2)^(Fintype.card J)) := by
  apply ((recovers_three h).small_rank hs.matching ht ht').trans_eq
  simp only [Index,Fintype.card_sum,Nat.cast_add]
  ring

end Pythagorean.Recovery
