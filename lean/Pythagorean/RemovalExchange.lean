import Pythagorean.RemovalSlices
import Pythagorean.JointResidue

/-!
# Freezing a finite product using a second independent draw

Exchange the unused coordinates with a second draw. Averaging
over that draw leaves the original correlation unchanged.
-/

noncomputable section

namespace Pythagorean.Removal

open Concentration
open scoped Classical

variable {X Y J : Type}

theorem mix_twice (S : Finset J) (a c : J → Y) :
    mix S (mix S a c) (mix S c a) = a := by
  ext j
  by_cases h : j ∈ S <;> simp [mix,h]

def exchange (X Y : Type) (S : Finset J) : Equiv.Perm ((J → Y) × X × (J → Y)) :=
  let e := fun p : (J → Y) × X × (J → Y) =>
    (mix S p.1 p.2.2,p.2.1,mix S p.2.2 p.1)
  have hi : Function.Involutive e := by
    rintro ⟨a,x,c⟩
    simp only [e,mix_twice]
  ⟨e,e,hi,hi⟩

theorem large_value [Fintype X] [Nonempty X] (f : X → ℝ) :
    ∃ x, |avg f| ≤ |f x| := by
  obtain ⟨x,_,h⟩ := Finset.exists_max_image Finset.univ (fun y => |f y|) Finset.univ_nonempty
  refine ⟨x,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [← avg_const (I := X) (-|f x|)]
    exact avg_mono fun y => (abs_le.mp (h y (Finset.mem_univ y))).1
  exact avg_le fun y => (abs_le.mp (h y (Finset.mem_univ y))).2

theorem freeze_average [Fintype X] [Fintype J] [Fintype Y] [Nonempty Y] (S : Finset J)
    (f g : X × (J → Y) → ℝ) (hf : ∀ x a c, f (x,mix S a c) = f (x,a)) :
    ∃ c, |avg (fun p => f p * g p)| ≤
      |avg (fun p : X × (J → Y) => f p * g (p.1,mix S p.2 c))| := by
  let h := fun p : (J → Y) × X × (J → Y) => f p.2 * g p.2
  have h₁ : avg h = avg (fun p => f p * g p) := by
    rw [avg_prod]
    exact avg_const (I := J → Y) (avg fun p => f p * g p)
  have h₂ : avg h = avg (fun c => avg (fun p : X × (J → Y) =>
      f p * g (p.1,mix S p.2 c))) := by
    rw [← avg_equiv (exchange X Y S),avg_prod]
    apply avg_congr
    intro c
    apply avg_congr
    rintro ⟨x,a⟩
    change f (x,mix S a c) * g (x,mix S a c) = _
    rw [hf]
  rw [← h₁,h₂]
  exact large_value _

end Pythagorean.Removal

