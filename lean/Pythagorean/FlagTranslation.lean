import Mathlib

/-!
# Moving an incident pair by a unit step

The two-axis argument needs only integer points of one projective
line. This calculation bypasses the construction of the entire
rational projective plane. It works in arbitrary abelian groups.
-/

namespace Pythagorean.Faces

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

structure Flags (A B : Type) [AddCommGroup A] [AddCommGroup B] where
  holds : A → B → Prop
  zeroL : ∀ b, holds 0 b
  zeroR : ∀ a, holds a 0
  subL : ∀ {a a' b}, holds a b → holds a' b → holds (a-a') b
  subR : ∀ {a b b'}, holds a b → holds a b' → holds a (b-b')

namespace Flags

variable (R : Flags A B) {a u c : A} {b v w : B}

theorem addL (h : R.holds a b) (h' : R.holds u b) : R.holds (a+u) b := by
  simpa using R.subL h (R.subL (R.zeroL b) h')

theorem addR (h : R.holds a b) (h' : R.holds a v) : R.holds a (b+v) := by
  simpa using R.subR h (R.subR (R.zeroR a) h')

theorem multipleL (h : R.holds a b) (n : ℕ) : R.holds (n • a) b := by
  induction n with
  | zero => simpa using R.zeroL b
  | succ n ih => rw [succ_nsmul]; exact R.addL ih h

theorem multipleR (h : R.holds a b) (n : ℕ) : R.holds a (n • b) := by
  induction n with
  | zero => simpa using R.zeroR a
  | succ n ih => rw [succ_nsmul]; exact R.addR ih h

/-- The eight marked point-line pairs. -/
structure Seeds (a u c : A) (b v w : B) : Prop where
  av : R.holds a v
  aw : R.holds a w
  ub : R.holds u b
  uw : R.holds u w
  cb : R.holds c b
  cv : R.holds c v
  unit : R.holds (a+u) (b-v)
  diagonal : R.holds (a+c) (b-w)

theorem auxiliary (s : R.Seeds a u c b v w) : R.holds (u-c) (v+w) := by
  have h₁ := R.subR s.unit (R.addL s.aw s.uw)
  have h₂ := R.subR s.diagonal (R.addL s.av s.cv)
  rw [sub_right_comm b w v] at h₂
  have h₃ := R.subL h₁ h₂
  rw [add_sub_add_left_eq_sub] at h₃
  have h₄ := R.subR (R.subL s.ub s.cb) h₃
  rwa [show b - (b-v-w) = v+w by abel] at h₄

theorem step (s : R.Seeds a u c b v w) (n : ℕ)
    (hn : R.holds (n • a + u) (b - n • v)) :
    R.holds ((n+1) • a + u) (b - (n+1) • v) := by
  have ht := R.subL hn (R.subR s.cb (R.multipleR s.cv n))
  have hh := R.addL (R.multipleL (R.addR s.av s.aw) n) (R.auxiliary s)
  rw [← add_sub_assoc] at hh
  have hm := R.subR ht hh
  have hd := R.subR s.diagonal (R.multipleR (R.addL s.av s.cv) (n+1))
  rw [show b - n • v - (v+w) = b - w - (n+1) • v by rw [succ_nsmul]; abel] at hm
  have hp := R.addL hm hd
  rw [show n • a + u - c + (a+c) = (n+1) • a + u by rw [succ_nsmul]; abel] at hp
  have hq := R.addR hp (R.addL (R.multipleL s.aw (n+1)) s.uw)
  rwa [show b - w - (n+1) • v + w = b - (n+1) • v by abel] at hq

theorem all_nat (s : R.Seeds a u c b v w) (n : ℕ) : R.holds (n • a + u) (b - n • v) := by
  induction n with
  | zero => simpa using s.ub
  | succ n ih => exact R.step s n ih

end Flags

end Pythagorean.Faces

