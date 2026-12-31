import Pythagorean.ArrayTransfer
import Pythagorean.FieldSlopes

/-!
# Accumulating independent dilations on a single axis
-/

namespace Pythagorean.Faces.Layer

open Set Function

variable {I M : Type} [DecidableEq I] {i j : I} {s : Finset I}
    {v : M → Position I} {n : M → ℕ}

def dilateSet (s : Finset I) (v : M → Position I) (n : M → ℕ) : M → Position I :=
  fun m i => if i ∈ s then n m • v m i else v m i

theorem dilate_apply (v : M → Position I) (n : M → ℕ) (i j : I) (m : M) :
    dilateAt v i n m j = if j = i then n m • v m j else v m j := by
  by_cases h : j = i
  · subst j
    simp [dilateAt,changeAt]
  simp [dilateAt,changeAt,h,update_of_ne]

theorem dilate_live (hv : ∀ m, Live (v m)) (hn : ∀ m, 0 < n m) (i : I) :
    ∀ m, Live (dilateAt v i n m) :=
  fun m => (hv m).update i (AxisSystem.multiple_ne (hv m i) (hn m))

theorem dilateSet_live (hv : ∀ m, Live (v m)) (hn : ∀ m, 0 < n m) (s : Finset I) :
    ∀ m, Live (dilateSet s v n m) := by
  intro m i
  unfold dilateSet
  split
  · exact AxisSystem.multiple_ne (hv m i) (hn m)
  exact hv m i

theorem dilate_insert (h : j ∉ s) (v : M → Position I) (n : M → ℕ) :
    dilateSet (insert j s) v n = dilateAt (dilateSet s v n) j n := by
  funext m i
  rw [dilate_apply]
  by_cases hi : i = j
  · subst i
    simp [dilateSet,h]
  simp [dilateSet,hi]

theorem dilate_comm (s : Finset I) (v : M → Position I) (i : I) (n : M → ℕ) :
    dilateAt (dilateSet s v n) i n = dilateSet s (dilateAt v i n) n := by
  funext m j
  simp only [dilate_apply,dilateSet]
  split_ifs <;> rfl

theorem dilate_power (v : M → Position I) (i : I) (n : M → ℕ) (d : ℕ) :
    dilateAt (dilateAt v i n) i (fun m => n m ^ d) =
    dilateAt v i (fun m => n m ^ (d+1)) := by
  funext m j
  simp only [dilate_apply,pow_succ,mul_smul]
  split_ifs <;> rfl

end Pythagorean.Faces.Layer

