import Pythagorean.SatingTower
import Pythagorean.SatingFields

/-!
# Scheduling the conditional expectation tests on the weighted joining
-/

noncomputable section

namespace Pythagorean.Sating

open Filter MeasureTheory Joint Successive TopologicalSpace

variable (P : Ultrafilter Five) (A : System)

def tasks (n : ℕ) := (exists_surjective_nat (FieldIndex × ℕ)).choose n

def probe (A : System) (P : Ultrafilter Five) (n : ℕ) : FieldIndex × A.Space P :=
  ((tasks n).1,denseSeq (A.Space P) (tasks n).2)

theorem test_list (d : FieldIndex) (k : ℕ) :
    ∃ n, probe A P n = (d,denseSeq (A.Space P) k) := by
  obtain ⟨n,hn⟩ := (exists_surjective_nat (FieldIndex × ℕ)).choose_spec (d,k)
  exact ⟨n,by simp only [probe,show tasks n = (d,k) from hn]⟩

def projectionGame : Game where
  Obj := System
  Arrow := Factor
  Test X := FieldIndex × X.Space P
  unit := Factor.refl
  comp := Factor.trans
  pull f v := (v.1,Joint.pull (f.joining P) v.2)
  score {X} v := ‖X.projection P v.1 v.2‖^2
  list X := probe X P
  pull_comp f g v := Prod.ext rfl (pull_comp (f.joining P) (g.joining P) v.2)
  mono {X Y} f v := energy_mono (X.info_le P v.1) (Y.info_le P v.1)
    (f.joining P) (f.info P v.1) v.2
  bounded v := by
    refine ⟨‖v.2‖^2,fun Y f => ?_⟩
    exact (energy_bound (Y.info_le P v.1) (Joint.pull (f.joining P) v.2)).trans_eq
      (by rw [LinearIsometry.norm_map])

def System.Sated (A : System) (P : Ultrafilter Five) :=
  ∀ (B : System) (f : Factor A B) (d : FieldIndex) (g : A.Space P),
    B.projection P d (pull (f.joining P) g) = pull (f.joining P) (A.projection P d g)

theorem System.sated_of_score
    (h : ∀ (B : System) (f : Factor A B) (d : FieldIndex) (g : A.Space P),
      ‖B.projection P d (pull (f.joining P) g)‖^2 = ‖A.projection P d g‖^2) :
    A.Sated P :=
  fun B f d g => pull_project_of_eq (A.info_le P d) (B.info_le P d)
    (f.joining P) (f.info P d) (f := g) (h B f d g)

end Pythagorean.Sating

