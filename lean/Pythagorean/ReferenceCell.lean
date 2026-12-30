import Pythagorean.Geometry
import Pythagorean.Joining

/-!
# Construction of the reference event

The positive event obtained from pair recurrence is smaller than the event
used in the energy argument. The latter only tests the base in slots two
and three, so that the separate conditional laws there are available.
-/

noncomputable section

namespace Pythagorean.Reference

open MeasureTheory Set Metric Filter

variable {V K G : Type*} [m : MeasurableSpace V]
  [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {ν : Measure V} {J : Joining ν} {W : MeasurableSpace V}

/-- One first-coordinate cell, one common base cell in the opposite pair,
    and simultaneous closeness for the whole palette. -/
theorem reference_cell {r : ℕ} (hW : W ≤ m)
    {D H : Set V} (hmD : MeasurableSet D) (hd : 0 < ν D)
    (hmH : MeasurableSet[W] H) (hh : 0 < ν H)
    (hp : J.PairBound) (hi : J.FirstIndependent D)
    {k : V → K} (hk : Measurable[W, ‹MeasurableSpace K›] k)
    {z : V → G} (hz : Measurable z)
    (hphase : ∀ᵐ t ∂J.law, z (left t) * z (mid t) = z (right t))
    {Q : K × G → Fin r → ℝ} (hQ : Continuous Q) {ε : ℝ} (he : 0 < ε) :
    ∃ A B : Set V, MeasurableSet A ∧ MeasurableSet[W] B ∧ A ⊆ D ∧ B ⊆ H ∧
    0 < J.law (block A B) ∧
      ∀ᵐ t ∂J.law, t ∈ block A B → ∀ i,
        |Q (k (mid t), z (mid t)) i - Q (k (right t), z (right t)) i| ≤ ε := by
  obtain ⟨α,β,ha,hb,hsmall,hclose⟩ := phase_geometry hQ he
  obtain ⟨U,hu,hU,hdiam⟩ := positive_cell hh k ha
  let B := H ∩ k ⁻¹' U
  have hmB : MeasurableSet[W] B := hmH.inter (hk hu.measurableSet)
  obtain ⟨L,hl,hL,hdiam'⟩ := positive_cell hU z hb
  let C := B ∩ z ⁻¹' L
  have hmC : MeasurableSet C := (hW _ hmB).inter (hz hl.measurableSet)
  let A := D ∩ z ⁻¹' ball 1 α
  have hmA : MeasurableSet A := hmD.inter (hz isOpen_ball.measurableSet)
  refine ⟨A,B,hmA,hmB,inter_subset_left,inter_subset_left,?_,?_⟩
  · have hsub : block D C ≤ᵐ[J.law] block A B := by
      filter_upwards [hphase] with t ht h
      have hs := hdiam' _ h.2.1.2 _ h.2.2.2
      have hs' := hsmall _ _ _ ht hs
      exact ⟨⟨h.1, mem_ball.mpr hs'⟩, h.2.1.1, h.2.2.1⟩
    exact (J.positive_block hp hi hd hL hmC).trans_le (measure_mono_ae hsub)
  · filter_upwards [hphase] with t ht h i
    exact hclose _ _ _ _ _ ht (mem_ball.mp h.1.2)
      (hdiam _ h.2.1.2 _ h.2.2.2) i

/-- Fix a single first colour while keeping a positive rectangle. -/
theorem fix_colour {r : ℕ} {C : V → Fin r} {I : Set (Fin r)} {D A B : Set V}
    (h : 0 < J.law (block A B)) (hs : A ⊆ D) (hc : ∀ᵐ v ∂ν, v ∈ D → C v ∈ I) :
    ∃ i ∈ I, 0 < J.law (block (A ∩ {v | C v = i}) B) := by
  have hl : ∀ᵐ t ∂J.law, left t ∈ D → C (left t) ∈ I :=
    J.fst.quasiMeasurePreserving.ae hc
  obtain ⟨i,hi⟩ := positive_piece h (fun i : I => left ⁻¹' {v | C v = i.val}) (by
    filter_upwards [hl] with t ht ht'
    exact ⟨⟨_,ht (hs ht'.1)⟩,rfl⟩)
  exact ⟨i.val,i.property,by rw [block_inter]; exact hi⟩

end Pythagorean.Reference

