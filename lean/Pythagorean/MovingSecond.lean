import Pythagorean.ClusterBound

/-!
# A common cluster bound for all compact projections of a moving atom
-/

noncomputable section

namespace Pythagorean.Local

open Filter Set Bohr Labels Sieve Successive
open scoped Topology

variable {P : Ultrafilter Five} {ε : ℝ} {n : ℕ} {G : Type} [CommGroup G] {f : D → G}
  {X : Type} [CommGroup X] [MetricSpace X] [CompactSpace X] [IsTopologicalGroup X]

def Heavy (P : Ultrafilter Five) (f : D → G) (ε : ℝ) :=
  ∃ v : Five → G, ¬ ∀ᶠ i in (P : Filter Five),
    (weights i).mean ({p | f (legTwo p) = v i}.indicator fun _ => (1:ℝ)) < ε

omit [IsTopologicalGroup X] in
theorem Heavy.approaches (h : Heavy P f ε) (χ : G →* X) :
    ∃ a : X, Approaches P (χ ∘ f) a ε := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨a,ha⟩ := circle_limit P (χ ∘ v)
  refine ⟨a,fun δ hδ hn => hv ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp ha δ hδ,hn] with i hi hi'
  refine ((weights i).mean_mono ?_).trans_lt hi'
  intro p
  by_cases he : f (legTwo p) = v i
  · have he' : dist ((χ ∘ f) (legTwo p)) a < δ := by rw [Function.comp_apply,he]; exact hi
    simp only [indicator_of_mem (show p ∈ {p | f (legTwo p) = v i} from he),
      indicator_of_mem (show p ∈ {p | dist ((χ ∘ f) (legTwo p)) a < δ} from he'),le_refl]
  rw [indicator_of_notMem (show p ∉ {p | f (legTwo p) = v i} from he)]
  exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem Heavy.forbid (h : Heavy P f ε) (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (he : 0 < ε) {B : Finset G} (hb : MovingWindow f B)
    (hn : ((B.card+1:ℕ):ℝ) < n * (ε/2)) (χ : G →* X) (hχ : Observes χ)
    (z : Fin n → X) (hz : ∀ i, MapClusterPt (z i) near (χ ∘ f)) : ¬Function.Injective z := by
  intro hi
  obtain ⟨a,hh⟩ := h.approaches χ
  obtain ⟨σ,q,x,y,ht,hx,hq⟩ := return_shifts hp ha hh he hn hz
  exact (Nat.not_succ_le_self _) (moving_bound (x := x) (y := y) (q := q) hb χ hχ
    (hi.comp σ.injective) ht hx hq)

end Pythagorean.Local

