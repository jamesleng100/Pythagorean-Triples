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

theorem Hits.approaches {ε : ℝ} {b : D → Circle}
    (hh : Hits P E b a) (he : Rich weights P E ε) (hε : 0 < ε) :
    Approaches P b a (ε/2) := by
  intro δ hδ hn
  apply he.remove hε (hh δ hδ)
  filter_upwards [hn] with i hi
  refine ((weights i).mean_mono ?_).trans_lt hi
  intro p
  by_cases hx : dist (b (legTwo p)) a < δ
  · by_cases hp : p ∈ E <;> simp [hp,hx,hx.not_ge]
  by_cases hp : p ∈ E <;> simp [hp,hx,le_of_not_gt hx]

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
  obtain ⟨σ,q,x,y,ht,hx,hq⟩ := return_shifts hp ha (hh.approaches hr hε)
    (half_pos hε) ((div_lt_iff₀ (by positivity : 0 < ε/2/2)).mp hn) (z := z) (fun j => (e j.val).property)
  exact (Nat.not_succ_le_self _) (moving_bound (x := x) (y := y) (q := q) hB χ (fun ho => ho.circle χ)
    (hz.comp σ.injective) ht hx hq)

end Pythagorean.Local

