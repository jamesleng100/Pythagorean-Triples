import Mathlib

/-!
# Simultaneous maximization along a tower of extensions

A test can include the index of the factor on which to project.
No amalgamation of two extensions is required. Once a test has
been processed, the estimate holds on every further extension.
-/

noncomputable section

namespace Pythagorean.Sating

open Set

structure Game where
  Obj : Type 1
  Arrow : Obj → Obj → Type
  Test : Obj → Type
  unit : ∀ X, Arrow X X
  comp : ∀ {X Y Z}, Arrow X Y → Arrow Y Z → Arrow X Z
  pull : ∀ {X Y}, Arrow X Y → Test X → Test Y
  score : ∀ {X}, Test X → ℝ
  list : ∀ X, ℕ → Test X
  pull_comp : ∀ {X Y Z} (f : Arrow X Y) (g : Arrow Y Z) (v : Test X),
    pull (comp f g) v = pull g (pull f v)
  mono : ∀ {X Y} (f : Arrow X Y) (v : Test X), score v ≤ score (pull f v)
  bounded : ∀ {X} (v : Test X), ∃ b : ℝ, ∀ (Y) (f : Arrow X Y), score (pull f v) ≤ b

namespace Game

variable (G : Game) {X Y Z : G.Obj}

def Near (v : G.Test X) (ε : ℝ) (f : G.Arrow X Y) :=
  ∀ (Z) (g : G.Arrow X Z), G.score (G.pull g v) ≤ G.score (G.pull f v) + ε

theorem approach (v : G.Test X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : G.Obj) (f : G.Arrow X Y), G.Near v ε f := by
  let s := {a : ℝ | ∃ (Y : G.Obj) (f : G.Arrow X Y), G.score (G.pull f v) = a}
  have hn : s.Nonempty := ⟨_,X,G.unit X,rfl⟩
  obtain ⟨b,hb⟩ := G.bounded v
  have hu : BddAbove s := by
    refine ⟨b,?_⟩
    rintro _ ⟨Y,f,rfl⟩
    exact hb Y f
  obtain ⟨a,⟨Y,f,rfl⟩,ha⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup s) hε)
  refine ⟨Y,f,fun Z g => (le_csSup hu ⟨Z,g,rfl⟩).trans ?_⟩
  linarith

def request (n : ℕ) := (Nat.unpair n).1.unpair

def tolerance (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem visit (i k b : ℕ) :
    ∃ n, i ≤ n ∧ b ≤ n ∧ request n = (i,k) := by
  exact ⟨Nat.pair (Nat.pair i k) b,(Nat.left_le_pair i k).trans (Nat.left_le_pair _ _),
    Nat.right_le_pair _ _,by simp [request]⟩

theorem late (i k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n, i ≤ n ∧ request n = (i,k) ∧ tolerance n < ε := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1 / ε)
  obtain ⟨n,hi,hn,hr⟩ := visit i k b
  refine ⟨n,hi,hr,?_⟩
  unfold tolerance
  rw [div_lt_iff₀ (by positivity),mul_comm]
  have h : (b:ℝ) ≤ n := by exact_mod_cast hn
  exact (div_lt_iff₀ he).mp (by linarith : 1 / ε < (n:ℝ) + 1)

end Game
end Pythagorean.Sating

