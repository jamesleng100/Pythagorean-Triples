import Pythagorean.ClusterShifts
import Pythagorean.MovingRatio

/-!
# A concentrated circle value forces finitely many local limits
-/

noncomputable section

namespace Pythagorean.Local

open Set Bohr Labels Filter Successive Sieve
open scoped Topology

variable {P : Ultrafilter Five} {E : Set Param} {a : Circle}
  {G : Type} [CommGroup G] {f : D → G}

theorem Hits.finite_clusters (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (he : ¬ Rare weights P E) (hf : FiniteDefect f) (χ : G →* Circle)
    (hh : Hits P E (χ ∘ f) a) : {z | MapClusterPt z near (χ ∘ f)}.Finite := by
  classical
  obtain ⟨B,hB⟩ := moving_window hf
  obtain ⟨ε,hε,hr⟩ := Recovery.not_rare_lower he
  let k := B.card + 1
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)/(ε/2/2))
  let C := {z | MapClusterPt z near (χ ∘ f)}
  by_contra hi
  have : Infinite C := Set.Infinite.to_subtype hi
  let e := Infinite.natEmbedding C
  let z := fun j : Fin n => (e j.val).val
  have hz : Function.Injective z := fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  obtain ⟨σ,q,x,y,ht,hx,hq⟩ := return_shifts hp ha (show Rich weights P E ε from hr)
    hε ((div_lt_iff₀ (by positivity : 0 < ε/2/2)).mp hn) hh (z := z) (fun j => (e j.val).property)
  exact (Nat.not_succ_le_self _) (moving_bound (x := x) (y := y) (q := q) hB χ
    (hz.comp σ.injective) ht hx hq)

end Pythagorean.Local

