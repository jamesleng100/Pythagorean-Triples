import Pythagorean.SatingDensity

/-!
# Existence of a sated extension for the weighted joining

A single tower enforces every requested conditional expectation
identity on every further extension in the category.
-/

noncomputable section

namespace Pythagorean.Sating

open Set MeasureTheory Filter Joint Spectrum Successive TopologicalSpace

variable (P : Ultrafilter Five) (A : System)

def planned : Chain where
  A := (projectionGame P).stage A
  f := (projectionGame P).step A

namespace Cone

variable {P A} {μ : Measure (planned P A).Path} [IsProbabilityMeasure μ]
  (h : (planned P A).Valid μ) (hs : Cube.Structure)

theorem compatible (i : ℕ) (v : (projectionGame P).Test ((projectionGame P).stage A i)) :
    (projectionGame P).pull (h.projection hs i) v =
      (projectionGame P).pull (h.projection hs (i+1))
        ((projectionGame P).pull ((projectionGame P).step A i) v) :=
  Prod.ext rfl (h.pull_compat hs P i v.2)

theorem stable : (h.limit hs).Sated P := by
  intro B e d g
  let t := pull (e.joining P)
  let L := (B.projection P d).comp t.toContinuousLinearMap -
    t.toContinuousLinearMap.comp ((h.limit hs).projection P d)
  suffices L g = 0 from sub_eq_zero.mp this
  refine h.test_dense hs P L ?_ g
  intro i k
  obtain ⟨n,hn⟩ := test_list P ((planned P A).A i) d k
  have he := (projectionGame P).stable_list A (h.projection hs)
    (compatible h hs) e i n
  let v := probe ((planned P A).A i) P n
  let F := pull ((h.projection hs i).joining P)
  change ‖B.projection P v.1 (t (F v.2))‖^2 =
      ‖(h.limit hs).projection P v.1 (F v.2)‖^2 at he
  unfold v at he
  rw [hn] at he
  exact sub_eq_zero.mpr (pull_project_of_eq ((h.limit hs).info_le P d)
    (B.info_le P d) (e.joining P) (e.info P d)
    (f := F (denseSeq (((planned P A).A i).Space P) k)) he)

end Cone

theorem exists_sated (hs : Cube.Structure) :
    ∃ B : System, Nonempty (Factor A B) ∧ B.Sated P := by
  obtain ⟨μ,h⟩ := (planned P A).exists_law
  exact ⟨h.limit hs,⟨h.projection hs 0⟩,Cone.stable h hs⟩

end Pythagorean.Sating

