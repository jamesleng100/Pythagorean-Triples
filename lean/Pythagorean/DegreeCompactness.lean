import Pythagorean.StackedSamples

/-!
# A compactness form of uniform algebraic determination

To bound the degree in an arbitrary collection of instances it
suffices to obtain algebraicity after passing to an arbitrary
sequence of those instances.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {A X K : Type} [Field K] {P : Ultrafilter ℕ}

theorem uniform_degrees (hp : (P : Filter ℕ) ≤ atTop)
    (Q : A → Ultrafilter X) (H : ∀ a, Subfield (Values (Q a) K)) (f : A → X → K)
    (h : ∀ a : ℕ → A, ∃ S : Set (ℕ × X → K),
      (∀ n t, t ∈ S → sampleMap (Q (a n)) (t ∘ Prod.mk n) ∈ H (a n)) ∧
      IsAlgebraic (Generated (stack P (Q ∘ a)) S)
        (sampleMap (stack P (Q ∘ a)) (fun u => f (a u.1) u.2))) :
    ∃ D : ℕ, ∀ a, Bounded (H a) (sampleMap (Q a) (f a)) D := by
  by_contra! hn
  choose a ha using hn
  obtain ⟨S,hs,he⟩ := h a
  obtain ⟨d,hd⟩ := bounded_on_stack (Q := Q ∘ a) (f := fun u => f (a u.1) u.2)
    (fun n => H (a n)) hs he
  obtain ⟨n,h₁,h₂⟩ := (hd.and ((eventually_ge_atTop d).filter_mono hp)).exists
  exact ha n (h₁.mono h₂)

def sections (a : ℕ → A) (S : A → Set (X → K)) :=
  {g : ℕ × X → K | ∀ n, g ∘ Prod.mk n ∈ S (a n)}

theorem uniform_hull_degrees (hp : (P : Filter ℕ) ≤ atTop)
    (Q : A → Ultrafilter X) (S T : A → Set (X → K)) (f : A → X → K)
    (h : ∀ a : ℕ → A,
      sampleMap (stack P (Q ∘ a)) (fun u => f (a u.1) u.2) ∈
        acl (Generated (stack P (Q ∘ a)) (sections a S))
          (sampleMap (stack P (Q ∘ a)) '' sections a T)) :
    ∃ D : ℕ, ∀ a, Bounded (hull (Generated (Q a) (S a)) (sampleMap (Q a) '' T a))
      (sampleMap (Q a) (f a)) D := by
  refine uniform_degrees hp Q _ f fun a => ⟨sections a S ∪ sections a T,?_,?_⟩
  · rintro n g (hg|hg)
    · exact base_le_hull (mem_generated _ (hg n))
    exact subset_hull (mem_image_of_mem _ (hg n))
  have hu := mem_acl.mp (h a)
  rw [hull_generated] at hu
  exact hu

end Pythagorean.Faces

