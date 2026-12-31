import Pythagorean.LocalAtom
import Pythagorean.LocalSamples
import Pythagorean.ClassifyComplex

/-!
# Uniform bounds for second-coordinate atoms and the local-to-global step
-/

noncomputable section

namespace Pythagorean.Local

open Set Sieve Labels Filter Successive Concentration Bohr

variable {P : Ultrafilter Five} {G : Type} [CommGroup G] {f : D → G} {E : Set Param}

theorem uniform_second (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (hf : FiniteDefect f) (hn : ¬ FiniteNear f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (P : Filter Five), ∀ b : G,
      (weights i).mean (fun p => flag (f (legTwo p) = b)) < ε := by
  classical
  let good := fun i b => (weights i).mean (fun p => flag (f (legTwo p) = b)) < ε
  have hb (i) : ∃ b, good i b → ∀ y, good i y := by
    by_cases he : ∀ y, good i y
    · exact ⟨1,fun _ => he⟩
    push Not at he
    exact ⟨he.choose,fun h' => (he.choose_spec h').elim⟩
  choose v hv using hb
  by_contra h
  apply hn
  refine Heavy.finite_near (f := f) ⟨v,?_⟩ hp ha hε hf
  intro hh
  apply h
  filter_upwards [hh] with i hi
  apply hv i
  have he : (fun p => flag (f (legTwo p) = v i)) =
      {p | f (legTwo p) = v i}.indicator (fun _ => (1:ℝ)) := by
    funext p
    by_cases hb : f (legTwo p) = v i <;> simp [flag,hb]
  unfold good
  rw [he]
  exact hi

theorem finite_from_local (hp : (P : Filter Five) ≤ five) (ht : RotationTest weights P)
    (hf : FiniteDefect f) (he : ¬ Rare weights P E) (hd : Determines f E)
    (hg : FiniteNear f) : (range f).Finite := by
  obtain ⟨B,hB,h⟩ := hg.second
  apply finite_first ht hf he hd hB
  apply (Rare.empty weights P).of_support
  filter_upwards [h.filter_mono hp] with i hi p hp hn
  exact hn (hi p hp)

end Pythagorean.Local

