import Pythagorean.Rotation
import Pythagorean.FibreSpread

/-!
# Many translates pass the same positive test

The lower bound need only hold frequently. A negligible part may be
discarded before selecting the test, with a uniform loss.
-/

noncomputable section

namespace Pythagorean.Bohr

open Filter Set TopologicalSpace
open scoped Topology

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι} {E A : Set Param} {ε : ℝ}

def Rich (u : ι → Weights) (P : Ultrafilter ι) (E : Set Param) (ε : ℝ) : Prop :=
  ¬ (∀ᶠ i in (P : Filter ι), (u i).mean (E.indicator fun _ => (1:ℝ)) < ε)

theorem Rich.remove (h : Rich u P E ε) (hp : 0 < ε) (hr : Rare u P A) :
    Rich u P (E \ A) (ε/2) := by
  intro hn
  apply h
  filter_upwards [hn,hr.eventually (gt_mem_nhds (half_pos hp))] with i hi hj
  have hb (p) : E.indicator (fun _ => (1:ℝ)) p ≤ (E \ A).indicator (fun _ => (1:ℝ)) p +
      A.indicator (fun _ => (1:ℝ)) p := by
    by_cases he : p ∈ E <;> by_cases ha : p ∈ A <;> simp [ha,he]
  refine ((u i).mean_mono hb).trans_lt ?_
  rw [Weights.mean_add]
  exact (add_lt_add hi hj).trans_eq (add_halves _)

variable {G : Type} [CommGroup G] [TopologicalSpace G] [MetrizableSpace G]
  [CompactSpace G] [IsTopologicalGroup G] {n k : ℕ}

theorem positive_translates (ht : RotationTest u P) (he : Rich u P E ε)
    (hn : (k:ℝ) < n * ε) (q : Fin n → D) (η : D →* G) (f : G × G → ℝ)
    (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    (h₁ : ∀ p ∈ E, f (η (legOne p),η (legTwo p)) = 1) :
    ∃ p, (k:ℝ) < ∑ i, f (η (q i) * η (legOne p),η (legTwo p)) := by
  classical
  let a := fun p => f (η (legOne p),η (legTwo p))
  let b := fun i p => f (η (q i) * η (legOne p),η (legTwo p))
  have hlim := tendsto_finsetSum Finset.univ fun i _ => ht η f hf (q i)
  rw [Finset.sum_const_zero] at hlim
  have hle (p) : E.indicator (fun _ => (1:ℝ)) p ≤ a p := by
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp]
      exact (h₁ p hp).ge
    · rw [indicator_of_notMem hp]
      exact h₀ _
  by_contra! h
  apply he
  filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr hn))] with i hi
  change (∑ j, (u i).mean (fun p => a p - b j p)) < n * ε - k at hi
  simp only [Weights.mean_sub,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  have hh : (u i).mean (fun p => ∑ j, b j p) ≤ (k:ℝ) :=
    ((u i).mean_mono h).trans_eq ((u i).mean_const _)
  rw [Weights.mean_sum] at hh
  have hm : (n:ℝ) * (u i).mean a < n * ε := by linarith
  exact ((u i).mean_mono hle).trans_lt (lt_of_mul_lt_mul_left hm (Nat.cast_nonneg _))

theorem many_indices (a : Fin n → ℝ) (ha : ∀ i, a i ≤ 1) (h : (k:ℝ) < ∑ i, a i) :
    ∃ j : Fin k ↪ Fin n, ∀ i, 0 < a (j i) := by
  classical
  let s := Finset.univ.filter fun i => 0 < a i
  have hb (i) : a i ≤ if i ∈ s then (1:ℝ) else 0 := by
    by_cases hi : 0 < a i
    · simpa [s,hi] using ha i
    · simpa [s,hi] using le_of_not_gt hi
  have hc := h.trans_le (Finset.sum_le_sum fun i _ => hb i)
  simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  have hk : k < s.card := by exact_mod_cast hc
  let j := (Fin.castLEEmb hk.le).trans (Fintype.equivFinOfCardEq
    (show Fintype.card ↥s = s.card from Fintype.card_coe _)).symm.toEmbedding
  exact ⟨j.trans (Function.Embedding.subtype (· ∈ s)),fun i => (Finset.mem_filter.mp (j i).2).2⟩

end Pythagorean.Bohr

