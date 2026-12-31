import Pythagorean.PrincipalLimit
import Pythagorean.PrincipalKernel

/-!
# Combining the individual finite groups of limiting labels
-/

noncomputable section

namespace Pythagorean.Principal

open Filter Set Gaussian Sieve Concentration
open scoped Classical

variable {ι I : Type} [Fintype I] (P : Ultrafilter ι) (H : I → ι → Subgroup D)

theorem limit_inter (x y : D) :
    limitMap P (fun n => ⨅ i, H i n) x = limitMap P (fun n => ⨅ i, H i n) y ↔
    ∀ i, limitMap P (H i) x = limitMap P (H i) y := by
  simp only [limit_same,Same,Subgroup.mem_iInf,eventually_all]

theorem joint_finite (h : ∀ i, FinitePrimeValues (limitMap P (H i))) :
    FinitePrimeValues (limitMap P (fun n => ⨅ i, H i n)) := by
  choose A hA hs using h
  let U := fun i => limitMap P (H i)
  let J := ⨅ i, (A i).comap (U i)
  let π := limitMap P (fun n => ⨅ i, H i n)
  refine ⟨J.map π,?_,?_⟩
  · choose v hv he using fun x : J.map π => (show ∃ y ∈ J, π y = x.val from x.property)
    have hc (x : J.map π) (i : I) : U i (v x) ∈ A i := Subgroup.mem_iInf.mp (hv x) i
    let f := fun x : J.map π => fun i => (⟨_,hc x i⟩ : A i)
    haveI : ∀ i, Finite (A i) := hA
    apply Finite.of_injective f
    intro x y hxy
    apply Subtype.ext
    rw [← he x,← he y]
    exact (limit_inter P H _ _).mpr fun i => congrArg Subtype.val (congrFun hxy i)
  refine (Sparse.biUnion (s := Finset.univ) (E := fun i => outside (U i) (A i))
    (fun i _ => hs i)).mono ?_
  intro p hp
  by_contra hh
  apply hp
  refine ⟨posNat p,Subgroup.mem_iInf.mpr (fun i => ?_),rfl⟩
  exact not_not.mp fun hi => hh (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hi⟩)

theorem joint_limit_atoms {N : ι → ℕ} (hn : ∀ n, 0 < N n) (ht : Tendsto N P atTop)
    {α : ℝ} (ha : 0 < α) {T : ι → Scheme} {k : ι → ℕ}
    (h : ∀ n, atoms (N n) (T n) (k n) α) :
    FinitePrimeValues (limitMap P (fun n => (T n).joint (k n))) := by
  apply joint_finite P (fun i n => (T n).prefixAt (k n) i)
  intro i
  exact atom_limit_group P _ hn ht ha (fun n => h n i)

end Pythagorean.Principal

