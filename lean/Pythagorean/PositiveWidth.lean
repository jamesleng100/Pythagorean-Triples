import Pythagorean.LeastFace
import Pythagorean.FreezeCube

/-!
# A missing list would reduce the dimension
-/

noncomputable section

namespace Pythagorean.Faces

open Set Finset

variable {d : ℕ} {K : Type} [Field K] {η : D →* Kˣ}

def merge (i : Fin d) (t : Tuple Unit) (y : Tuple (Fin d)) : Tuple (Variables d)
  | none => t ()
  | some j => y j - if j = i then t () else 0

theorem merge_covers (i : Fin d) (C : ℕ) : Covers C C (C+C) (merge i) := by
  intro N x hx
  let y := fun j => x (some j) + if j = i then x none else 0
  refine ⟨fun _ => x none,mem_cube.mpr fun _ => mem_cube.mp hx none,y,?_,?_⟩
  · apply mem_cube.mpr
    intro j
    rw [add_mul,Nat.cast_add]
    apply (abs_add_le _ _).trans
    refine add_le_add (mem_cube.mp hx _) ?_
    split
    · exact mem_cube.mp hx none
    simp only [abs_zero]
    positivity
  funext j
  cases j <;> simp [merge,y]

theorem merge_preserves (i : Fin d) (t : ℕ → Tuple Unit) :
    sumValue η ∘ unpack (merge i) t = sumValue η := by
  funext u
  apply congrArg (atInteger η)
  simp only [unpack,Fintype.sum_option,merge,sum_sub_distrib,sum_ite_eq',Finset.mem_univ,if_true]
  <;> abel

omit [Field K] in
theorem merge_omits (i : Fin d) (t : ℕ → Tuple Unit) {j : Fin d}
    {f : Sample (Variables d) → K} (h : Omits (some j) f) :
    Omits j (f ∘ unpack (merge i) t) := by
  intro n x y he
  apply h n (merge i (t n) x) (merge i (t n) y)
  rintro (_|k) hk
  · rfl
  simp only [merge,he k (fun he' => hk (congrArg some he'))]

theorem drop_top (w : Presentation (Variables d) K η) (i : Fin d) (h : w.topList = ∅) :
    Nonempty (Presentation (Fin d) K η) := by
  obtain ⟨t,ht⟩ := freeze w.large (merge i) (merge_covers i w.C) (by
    simp only [Variables,Fintype.card_option,Fintype.card_unit,add_comm])
  let π := unpack (merge i) t
  refine ⟨⟨_,_,ht,(fun f => f ∘ π) '' w.S,w.finite.image _,?_,?_⟩⟩
  · rintro _ ⟨f,hf,rfl⟩
    have he : ∃ j, Omits (some j) f := by
      by_contra hh
      exact Set.notMem_empty f (h ▸ (show f ∈ w.topList from ⟨hf,hh⟩))
    obtain ⟨j,hj⟩ := he
    exact ⟨j,merge_omits i t hj⟩
  intro Y Q ρ hp H hH
  rw [← merge_preserves (η := η) i t]
  exact w.law Q (π ∘ ρ) hp H fun f hf => hH _ ⟨f,hf,rfl⟩

theorem Least.width_pos {w : Presentation (Variables d) K η} (h : Least w) (hd : 0 < d) :
    0 < w.topList.ncard := by
  apply (Set.ncard_pos w.top_finite).mpr
  rw [Set.nonempty_iff_ne_empty]
  intro he
  obtain ⟨u⟩ := drop_top w ⟨0,hd⟩ he
  apply h.dimension (d-1) (by omega)
  exact ⟨u.relabel (Fintype.equivOfCardEq (by
    simp only [Variables,Fintype.card_option,Fintype.card_fin]
    omega))⟩

end Pythagorean.Faces

