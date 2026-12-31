import Pythagorean.BohrClusters
import Pythagorean.DiscreteDual
import Pythagorean.LocalSequence

/-!
# A moving atom at the second ratio forces local finiteness

A finite set of possible limits in the product of all characters is
separated by finitely many coordinates. A subsequence converging on
these coordinates must converge on all of them. Its consecutive
quotients would be a nontrivial null sequence.
-/

noncomputable section

namespace Pythagorean.Local

open Filter Set Bohr Sieve Labels Successive
open scoped Topology

variable {G : Type} [CommGroup G] {f : D → G} {P : Ultrafilter Five} {ε : ℝ}

theorem finite_projection {w : ℕ → Values G} {C : Set (Values G)}
    (hc : C.Finite) (hw : ∀ y, MapClusterPt y atTop w → y ∈ C) :
    ∃ (a : Values G) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 a) := by
  classical
  have : Finite C := hc.to_subtype
  let _ := Fintype.ofFinite C
  obtain ⟨t,ht⟩ := finite_distinction (v := ((↑) : C → Values G)) Subtype.val_injective
  let π := fun v : Values G => fun i => v (t i)
  have hπ : Continuous π := continuous_pi fun i => continuous_apply _
  obtain ⟨a,φ,hφ,ha⟩ := CompactSpace.tendsto_subseq (π ∘ w)
  obtain ⟨b,_,hb⟩ := isCompact_univ.exists_mapClusterPt
    (u := w ∘ φ) (f := atTop) (by simp)
  have h (y) (hy : MapClusterPt y atTop (w ∘ φ)) : y ∈ C ∧ π y = a := by
    obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hy
    exact ⟨hw y (hy.of_comp hφ.tendsto_atTop),
      tendsto_nhds_unique ((hπ.tendsto _).comp hu) (ha.mono_left hU)⟩
  refine ⟨b,φ,hφ,tendsto_nhds_of_unique_mapClusterPt ?_⟩
  intro y hy
  obtain ⟨hy',hp⟩ := h y hy
  obtain ⟨hb',hq⟩ := h b hb
  have he : (⟨y,hy'⟩ : C) = ⟨b,hb'⟩ := ht (hp.trans hq.symm)
  exact congrArg Subtype.val he

theorem finite_near_of_clusters (h : {v | MapClusterPt v near (readings ∘ f)}.Finite) :
    FiniteNear f := by
  by_contra hn
  obtain ⟨x,hx,hf⟩ := escape_sequence hn
  obtain ⟨a,φ,hφ,ht⟩ := finite_projection (w := (readings ∘ f) ∘ x) h
    (fun _ hu => hu.of_comp hx)
  let y := fun n => f (x (φ n))
  have he (n : ℕ) : y n / y (n+1) ≠ 1 := fun h =>
    hf _ _ (hφ (Nat.lt_succ_self n)) (div_eq_one.mp h)
  apply DiscreteDual.no_sequence he
  intro χ
  have hχ : Tendsto (fun n => χ (y n)) atTop (𝓝 (a χ)) :=
    ((continuous_apply χ).tendsto _).comp ht
  simp only [map_div]
  simpa only [Function.comp_def,div_self'] using hχ.div' (hχ.comp (tendsto_add_atTop_nat 1))

theorem Heavy.finite_near (h : Heavy P f ε) (hp : (P : Filter Five) ≤ five)
    (ha : Cancellation) (he : 0 < ε) (hf : FiniteDefect f) : FiniteNear f :=
  finite_near_of_clusters (h.bohr_clusters hp ha he hf)

theorem atom_near (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (hf : FiniteDefect f) {b : G} (h : ¬ Rare weights P {p | f (legTwo p) = b}) :
    FiniteNear f := by
  obtain ⟨ε,he,hr⟩ := Recovery.not_rare_lower h
  exact (show Heavy P f ε from ⟨fun _ => b,hr⟩).finite_near hp ha he hf

end Pythagorean.Local

