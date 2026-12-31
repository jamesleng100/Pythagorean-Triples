import Pythagorean.RichTest

/-!
# Approximating simultaneous translates by actual solutions
-/

noncomputable section

namespace Pythagorean.Bohr

open Filter Set

theorem close_test {X : Type} [MetricSpace X] (C : Set X) {δ : ℝ} (hd : 0 < δ) :
    ∃ f : C(X,ℝ), (∀ x, f x ∈ Icc 0 1) ∧ (∀ x ∈ C, f x = 1) ∧
      ∀ x, 0 < f x → ∃ y ∈ C, dist x y < δ := by
  let V := ⋃ y ∈ C, Metric.ball y δ
  have hv : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hs : closure C ⊆ V := by
    intro x hx
    obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hx δ hd
    exact mem_iUnion₂.mpr ⟨y,hy,he⟩
  obtain ⟨f,h₀,h₁,hf⟩ := exists_continuous_zero_one_of_isClosed hv.isClosed_compl
    isClosed_closure (Set.disjoint_left.mpr fun _ h h' => h (hs h'))
  refine ⟨f,hf,fun _ h => h₁ (subset_closure h),fun x hx => ?_⟩
  have hh : x ∈ V := by
    by_contra hn
    exact hx.ne' (h₀ hn)
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hh
  exact ⟨y,hy,hxy⟩

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι} {E : Set Param} {ε δ : ℝ}
  {G : Type} [CommGroup G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G] {k n : ℕ}

theorem near_shifts (ht : RotationTest u P) (he : Rich u P E ε)
    (hn : (k:ℝ) < n * ε) (q : Fin n → D) (η : D →* G) (hd : 0 < δ) :
    ∃ (j : Fin k ↪ Fin n) (p : Param) (a : Fin k → Param), ∀ i, a i ∈ E ∧
      dist (η (q (j i)) * η (legOne p)) (η (legOne (a i))) < δ ∧
      dist (η (legTwo p)) (η (legTwo (a i))) < δ := by
  let b := fun p => (η (legOne p),η (legTwo p))
  obtain ⟨f,hf,h₁,h₀⟩ := close_test (b '' E) hd
  obtain ⟨p,hp⟩ := positive_translates ht he hn q η f f.continuous (fun x => (hf x).1)
    (fun x hx => h₁ _ ⟨x,hx,rfl⟩)
  obtain ⟨j,hj⟩ := many_indices _ (fun _ => (hf _).2) hp
  have hh (i) : ∃ a ∈ E, dist (η (q (j i)) * η (legOne p)) (η (legOne a)) < δ ∧
      dist (η (legTwo p)) (η (legTwo a)) < δ := by
    obtain ⟨_,⟨a,ha,rfl⟩,hd'⟩ := h₀ _ (hj i)
    exact ⟨a,ha,max_lt_iff.mp (by rw [Prod.dist_eq] at hd'; exact hd')⟩
  choose a ha ht' using hh
  exact ⟨j,p,a,fun i => ⟨ha i,ht' i⟩⟩

end Pythagorean.Bohr

