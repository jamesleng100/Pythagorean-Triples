import Pythagorean.GenericDirection

/-!
# The independent pairs used in the differential incidence calculation
-/

namespace Pythagorean.Faces.Lin3

variable {a b c : Axis}

theorem plus_second (h : Lin3 a b c) : Lin3 a (a+b) c := by
  simpa only [one_smul] using h.step 1

theorem diagonals (h : Lin3 a b c) : Lin2 (a+b) (a+c) :=
  h.plus_second.swap.plus_last

theorem skew (h : Lin3 a b c) : Lin2 (b-c) (a+c) := by
  intro i j he
  have ht : j • a + i • b + (j-i) • c = 0 := by
    rw [smul_sub,smul_add] at he
    rw [sub_smul]
    exact (by abel : j • a + i • b + (j • c-i • c) =
      i • b - i • c + (j • a + j • c)).trans he
  exact ⟨(h _ _ _ ht).2.1,(h _ _ _ ht).1⟩

theorem diff (h : Lin3 a b c) : Lin2 a (b-c) := by
  rw [sub_eq_add_neg]
  exact h.neg_last.plus_last

end Pythagorean.Faces.Lin3

