import Mathlib

/-!
# Independence of integer directions
-/

namespace Pythagorean.Faces

variable {G : Type} [AddCommGroup G] {a b c : G}

def Lin2 (a b : G) :=
  ∀ i j : ℤ, i • a + j • b = 0 → i = 0 ∧ j = 0

def Lin3 (a b c : G) :=
  ∀ i j k : ℤ, i • a + j • b + k • c = 0 → i = 0 ∧ j = 0 ∧ k = 0

namespace Lin2

theorem symm (h : Lin2 a b) : Lin2 b a :=
  fun i j he => (h j i ((add_comm ..).trans he)).symm

theorem left (h : Lin2 a b) : a ≠ 0 := by
  intro ha
  exact one_ne_zero (h 1 0 (by simp [ha])).1

theorem right (h : Lin2 a b) : b ≠ 0 := h.symm.left

theorem neg_right (h : Lin2 a b) : Lin2 a (-b) := by
  intro i j he
  obtain ⟨hi,hj⟩ := h i (-j) (by simpa using he)
  exact ⟨hi,neg_eq_zero.mp hj⟩

theorem neg_left (h : Lin2 a b) : Lin2 (-a) b := h.symm.neg_right.symm

theorem add_right (h : Lin2 a b) : Lin2 a (a+b) := by
  intro i j he
  obtain ⟨hi,hj⟩ := h (i+j) j (by rw [add_smul,add_assoc,← smul_add]; exact he)
  exact ⟨by omega,hj⟩

theorem add_left (h : Lin2 a b) : Lin2 (a+b) b := by
  rw [add_comm]
  exact h.symm.add_right.symm

theorem add_ne (h : Lin2 a b) : a+b ≠ 0 := h.add_right.right

theorem sub_right (h : Lin2 a b) : Lin2 a (a-b) := by
  rw [sub_eq_add_neg]
  exact h.neg_right.add_right

theorem mul_left (h : Lin2 a b) {n : ℕ} (hn : 0 < n) : Lin2 (n • a) b := by
  intro i j he
  have hn' : (n:ℤ) ≠ 0 := by omega
  obtain ⟨hi,hj⟩ := h (i*n) j (by rw [mul_smul,natCast_zsmul]; exact he)
  exact ⟨(mul_eq_zero.mp hi).resolve_right hn',hj⟩

theorem mul_right (h : Lin2 a b) {n : ℕ} (hn : 0 < n) : Lin2 a (n • b) :=
  (h.symm.mul_left hn).symm

theorem step (h : Lin2 a b) (n : ℕ) : Lin2 a (n • a+b) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [succ_nsmul',add_assoc]; exact ih.add_right

end Lin2

namespace Lin3

theorem swap (h : Lin3 a b c) : Lin3 b a c := by
  intro i j k he
  obtain ⟨hj,hi,hk⟩ := h j i k (by rw [add_comm (j • a)]; exact he)
  exact ⟨hi,hj,hk⟩

theorem swap_last (h : Lin3 a b c) : Lin3 a c b := by
  intro i j k he
  obtain ⟨hi,hk,hj⟩ := h i k j (by rw [add_right_comm]; exact he)
  exact ⟨hi,hj,hk⟩

theorem first_two (h : Lin3 a b c) : Lin2 a b :=
  fun i j he => (h i j 0 (by simpa using he)).imp id And.left

theorem first_last (h : Lin3 a b c) : Lin2 a c := h.swap_last.first_two

theorem last_two (h : Lin3 a b c) : Lin2 b c := h.swap.first_last

theorem plus_last (h : Lin3 a b c) : Lin2 a (b+c) := by
  intro i j he
  exact (h i j j (by rw [add_assoc,← smul_add]; exact he)).imp id And.left

theorem plus_first (h : Lin3 a b c) : Lin2 (a+b) c :=
  h.swap_last.swap.plus_last.symm

theorem neg_last (h : Lin3 a b c) : Lin3 a b (-c) := by
  intro i j k he
  obtain ⟨hi,hj,hk⟩ := h i j (-k) (by simpa using he)
  exact ⟨hi,hj,neg_eq_zero.mp hk⟩

theorem step (h : Lin3 a b c) (n : ℕ) : Lin3 a (n • a+b) c := by
  intro i j k he
  obtain ⟨hi,hj,hk⟩ := h (i+j*(n:ℤ)) j k (by
    rw [add_smul,mul_smul,natCast_zsmul,add_assoc (i • a),← smul_add]
    exact he)
  rw [hj,zero_mul,add_zero] at hi
  exact ⟨hi,hj,hk⟩

end Lin3

end Pythagorean.Faces

