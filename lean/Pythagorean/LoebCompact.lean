import Pythagorean.LoebSets

/-!
# Countable covers of internal sets have finite subcovers
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Set MeasureTheory Sieve Concentration
open scoped Topology ENNReal ComplexConjugate

namespace Scale

variable {S : Scale}

theorem finite_cover {A : Set S.Point} {B : ℕ → Set S.Point}
    (ha : A ∈ S.basic) (hb : ∀ n, B n ∈ S.basic) (h : A ⊆ ⋃ n, B n) :
    ∃ m : ℕ, A ⊆ ⋃ n ∈ Finset.range m, B n := by
  classical
  obtain ⟨A,rfl⟩ := ha
  choose b he using (show ∀ n, ∃ b : S.Sets, S.box b = B n from hb)
  simp_rw [← he] at h ⊢
  by_contra hn
  rw [not_exists] at hn
  have hg (m : ℕ) : ∀ᶠ i in S.U, ∃ x : S.G i, ∀ k < m, x ∈ A i ∧ x ∉ b k i := by
    obtain ⟨x,hx,ht⟩ := Set.not_subset.mp (hn m)
    have hf : ∀ᶠ i in S.U, ∀ k : Fin m, x i ∉ b k i := by
      refine eventually_all.mpr fun k => Ultrafilter.eventually_not.mpr ?_
      exact fun hh => ht (mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr k.isLt,hh⟩)
    filter_upwards [hf,hx] with i hi hi'
    exact ⟨x i,fun k hk => ⟨hi',hi ⟨k,hk⟩⟩⟩
  obtain ⟨x,hx⟩ := simultaneous (S := S) (X := S.G)
    (fun k i x => x ∈ A i ∧ x ∉ b k i) hg
  have hx' : (⟨x⟩ : S.Point) ∈ S.box A := (hx 0).mono fun _ hi => hi.1
  obtain ⟨k,hk⟩ := mem_iUnion.mp (h hx')
  exact (Ultrafilter.eventually_not.mp ((hx k).mono fun _ hi => hi.2)) hk

theorem sigma (m : AddContent ℝ≥0∞ S.basic) : m.IsSigmaSubadditive := by
  intro f hf h
  obtain ⟨n,hn⟩ := finite_cover h hf (Set.Subset.refl _)
  have he : (⋃ i, f i) = ⋃ i ∈ Finset.range n, f i :=
    Set.Subset.antisymm hn (iUnion₂_subset fun i _ => subset_iUnion _ i)
  rw [he]
  exact (addContent_biUnion_le S.ring_sets (s := f) (S := Finset.range n)
    (fun i _ => hf i)).trans (ENNReal.sum_le_tsum _)

end Scale
end Pythagorean.Cube

