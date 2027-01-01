import Pythagorean.SatingGame

/-!
# Retaining all previous tests in a countable tower
-/

noncomputable section

namespace Pythagorean.Sating.Game

variable (G : Game)

structure Register where
  obj : G.Obj
  old : ℕ → ℕ → G.Test obj

def Register.read (s : G.Register) (n i k : ℕ) : G.Test s.obj :=
  if i < n then s.old i k else G.list s.obj k

def scheduledTest (n : ℕ) (s : G.Register) :=
  s.read G n (request n).1 (request n).2

def target (n : ℕ) (s : G.Register) :=
  (G.approach (G.scheduledTest n s) (tolerance_pos n)).choose

def move (n : ℕ) (s : G.Register) : G.Arrow s.obj (G.target n s) :=
  (G.approach (G.scheduledTest n s) (tolerance_pos n)).choose_spec.choose

def advance (n : ℕ) (s : G.Register) : G.Register where
  obj := G.target n s
  old i k := G.pull (G.move n s) (s.read G n i k)

variable (X : G.Obj)

def run : ℕ → G.Register :=
  Nat.rec (motive := fun _ => G.Register) ⟨X,fun _ => G.list X⟩ (fun n s => G.advance n s)

def stage (n : ℕ) := (G.run X n).obj

def step (n : ℕ) : G.Arrow (G.stage X n) (G.stage X (n+1)) :=
  G.move n (G.run X n)

def read (n i k : ℕ) : G.Test (G.stage X n) := (G.run X n).read G n i k

theorem step_near {i k n : ℕ} (h : request n = (i,k)) :
    G.Near (G.read X n i k) (tolerance n) (G.step X n) := by
  have ht : G.Near (G.scheduledTest n (G.run X n)) (tolerance n) (G.step X n) :=
    (G.approach (G.scheduledTest n (G.run X n)) (tolerance_pos n)).choose_spec.choose_spec
  unfold scheduledTest at ht
  rw [h] at ht
  exact ht

theorem track {n i : ℕ} (hi : i ≤ n) (k : ℕ) :
    G.read X (n+1) i k = G.pull (G.step X n) (G.read X n i k) := by
  exact (if_pos (show i < n+1 from Nat.lt_succ_of_le hi) :
    (G.run X (n+1)).read G (n+1) i k = (G.run X (n+1)).old i k)

variable {Y : G.Obj} (p : ∀ n, G.Arrow (G.stage X n) Y)
  (hp : ∀ n v, G.pull (p n) v = G.pull (p (n+1)) (G.pull (G.step X n) v))

include hp in
theorem retained {n i : ℕ} (hi : i ≤ n) (k : ℕ) :
    G.pull (p i) (G.list (G.stage X i) k) = G.pull (p n) (G.read X n i k) := by
  induction n,hi using Nat.le_induction with
  | base => simp [read,Register.read,stage]
  | succ n h ih => rw [ih,hp n,G.track X h k]

include hp in
theorem stable_list {Z : G.Obj} (e : G.Arrow Y Z) (i k : ℕ) :
    G.score (G.pull e (G.pull (p i) (G.list (G.stage X i) k))) =
      G.score (G.pull (p i) (G.list (G.stage X i) k)) := by
  refine le_antisymm ?_ (G.mono _ _)
  by_contra! h
  obtain ⟨n,hi,hr,ht⟩ := late i k (sub_pos.mpr h)
  have hh := G.step_near X hr Z (G.comp (p n) e)
  rw [G.pull_comp,← G.retained X p hp hi k] at hh
  have hu := G.mono (p (n+1)) (G.pull (G.step X n) (G.read X n i k))
  rw [← hp n,← G.retained X p hp hi k] at hu
  linarith

end Pythagorean.Sating.Game

