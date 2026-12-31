import Pythagorean.MovingSecond

/-!
# Finitely many limits in the product of all circle characters
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter Bohr Sieve Labels Successive
open scoped Topology

abbrev Values (G : Type) [CommGroup G] := (G →* Circle) → Circle

variable {G I : Type} [CommGroup G]

def readings (g : G) : Values G := fun χ => χ g

theorem finite_distinction {v : I → Values G} (hv : Function.Injective v) :
    ∃ t : I × I → (G →* Circle), Function.Injective (fun i j => v i (t j)) := by
  classical
  have h (j : I × I) : ∃ χ, j.1 ≠ j.2 → v j.1 χ ≠ v j.2 χ := by
    by_cases hj : j.1 = j.2
    · exact ⟨1,fun h => (h hj).elim⟩
    obtain ⟨χ,hχ⟩ := Function.ne_iff.mp (hv.ne hj)
    exact ⟨χ,fun _ => hχ⟩
  choose t ht using h
  exact ⟨t,fun i j he => Classical.byContradiction fun h => ht (i,j) h (congrFun he (i,j))⟩

def project (t : I → (G →* Circle)) : G →* (I → Circle) := MonoidHom.pi t

theorem project_observes (t : I → (G →* Circle)) : Observes (project t) := by
  intro J U b x h
  exact tendsto_pi_nhds.mpr fun i => h.circle (t i)

variable {ε : ℝ} {f : D → G} {P : Ultrafilter Five}

theorem Heavy.bohr_clusters (h : Heavy P f ε) (hp : (P : Filter Five) ≤ five)
    (ha : Cancellation) (he : 0 < ε) (hf : FiniteDefect f) :
    {v | MapClusterPt v near (readings ∘ f)}.Finite := by
  classical
  obtain ⟨B,hB⟩ := moving_window hf
  obtain ⟨n,hn⟩ := exists_nat_gt (((B.card+1:ℕ):ℝ)/(ε/2))
  let C := {v | MapClusterPt v near (readings ∘ f)}
  by_contra hi
  have : Infinite C := Set.Infinite.to_subtype hi
  let e := Infinite.natEmbedding C
  let v := fun j : Fin n => (e j.val).val
  have hv : Function.Injective v := fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  obtain ⟨t,ht⟩ := finite_distinction hv
  have hc : Continuous (fun x : Values G => fun i => x (t i)) :=
    continuous_pi fun _ => continuous_apply _
  refine h.forbid hp ha he hB ((div_lt_iff₀ (half_pos he)).mp hn) (project t)
    (project_observes t) _ ?_ ht
  intro i
  have hv' : MapClusterPt (v i) near (readings ∘ f) := (e i.val).property
  exact hv'.continuousAt_comp hc.continuousAt

end Pythagorean.Local

