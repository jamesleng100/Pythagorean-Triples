import Pythagorean.LinearTest

/-!
# One logarithmic test for an arbitrary finite sample

Apply a first-order test. On the pairs which it misses, use induction
and then perturb the first test by a small multiple of the second.
-/

noncomputable section

namespace Pythagorean.Infinitesimal

open Filter
open scoped Topology

variable {R I : Type} [CommRing R] [Algebra ℚ R]
  {x y : I → Rˣ} {a b : I → ℚ} {ε : ℝ}

theorem finite_tests (hε : 0 < ε) (s : Finset I)
    (hu : ∀ i ∈ s, (x i:R) - 1 ∈ Ideal.jacobson (⊥ : Ideal R) ∧
      (y i:R) - 1 ∈ Ideal.jacobson (⊥ : Ideal R))
    (he : ∀ i ∈ s, a i • ((x i:R)-1) + b i • ((y i:R)-1) = 0)
    (hn : ∀ i ∈ s, x i ≠ 1 ∨ y i ≠ 1) :
    ∃ L : Log R, ∀ i ∈ s, fit ε (a i) (b i) (test L (x i)) (test L (y i)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨L,hL,i,hi,hm⟩ := linear_test hs hu he hn
      let s' := s.filter fun j => test L (x j) = 0 ∧ test L (y j) = 0
      have hlt : s' ⊂ s := by
        refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
        have hh := (Finset.mem_filter.mp (h hi)).2
        exact hm.elim (fun hx => hx hh.1) (fun hy => hy hh.2)
      obtain ⟨F,hF⟩ := ih s' hlt (fun j hj => hu j (hlt.1 hj))
        (fun j hj => he j (hlt.1 hj)) (fun j hj => hn j (hlt.1 hj))
      have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : s,
          fit ε (a j.val) (b j.val) (test L (x j.val) + t*test F (x j.val))
            (test L (y j.val) + t*test F (y j.val)) := by
        apply eventually_all.mpr
        intro j
        exact perturb hε _ _ _ _ _ _ (hL j.val j.property) fun h₁ h₂ =>
          hF _ (Finset.mem_filter.mpr ⟨j.property,h₁,h₂⟩)
      obtain ⟨t,ht⟩ := ht.exists
      exact ⟨L + t • F,fun j hj => ht ⟨j,hj⟩⟩
    · exact ⟨0,fun j hj => (hs ⟨j,hj⟩).elim⟩

end Pythagorean.Infinitesimal

