import Pythagorean.BlockEnergy
import Pythagorean.ReferenceCell
import Pythagorean.Diagonal

/-!
# The single-reference implication

The estimates below combine a weighted pair lower bound, independence,
conditional stability, a projection identity and approximation by compact
phase models. The construction of these inputs is a separate problem.
-/

noncomputable section

namespace Pythagorean.Reference

open Set MeasureTheory Filter
open scoped ENNReal

variable {V K G : Type*} {W Z : MeasurableSpace V} [m : MeasurableSpace V]
  {ν : Measure V} [IsProbabilityMeasure ν] {r : ℕ}

def discrepancy (p u : Fin r → V → ℝ) (v : V) : ℝ :=
  ∑ i, |p i v - u i v|

omit m in
theorem discrepancy_nonneg (p u : Fin r → V → ℝ) (v : V) : 0 ≤ discrepancy p u v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit m in
theorem le_discrepancy (p u : Fin r → V → ℝ) (i : Fin r) (v : V) :
    |p i v - u i v| ≤ discrepancy p u v :=
  Finset.single_le_sum (f := fun i => |p i v - u i v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

omit [IsProbabilityMeasure ν] in
theorem discrepancy_integrable {p u : Fin r → V → ℝ}
    (h : ∀ i, Integrable (fun v => |p i v - u i v|) ν) :
    Integrable (discrepancy p u) ν :=
  integrable_finsetSum _ fun i _ => h i

variable [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommGroup G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {J : Joining ν} {C : V → Fin r} {d : Fin r → V → ℝ}

/-- The analytic conclusion on a fixed extension and finite phase model. -/
theorem positive_diagonal (hW : W ≤ Z) (hZ : Z ≤ m) (hs : J.Stable W)
    (hc : Measurable C) (hd : Means ν W C d) (hproj : Projected J C Z)
    (hp : J.PairBound)
    {I : Set (Fin r)} {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) (hgap : 3*ε < δ^2)
    (hi : J.FirstIndependent (palette d I δ))
    {k : V → K} (hk : Measurable[W, ‹MeasurableSpace K›] k)
    {z : V → G} (hz : Measurable z)
    (hphase : ∀ᵐ t ∂J.law, z (left t) * z (mid t) = z (right t))
    {Q : K × G → Fin r → ℝ} (hQ : Continuous Q)
    (hint : ∀ i, Integrable (fun v => |(ν[flag C i | Z]) v - Q (k v,z v) i|) ν)
    (hsmall : (∫ v, discrepancy (fun i => ν[flag C i | Z])
      (fun i v => Q (k v,z v) i) v ∂ν) < ε * ν.real (palette d I δ)) :
    ∃ a, 0 < J.law (sameBox C a) := by
  let D := palette d I δ
  let p := fun i => ν[flag C i | Z]
  let u := fun i v => Q (k v,z v) i
  let R := discrepancy p u
  have hr : Integrable R ν := discrepancy_integrable hint
  have hn : 0 ≤ᵐ[ν] R := Eventually.of_forall (discrepancy_nonneg p u)
  change (∫ v, R v ∂ν) < ε * ν.real D at hsmall
  have hmD : MeasurableSet[W] D := by
    letI : MeasurableSpace V := W
    exact measurable_palette hd.measurable I δ
  have hpos : 0 < ν D := by
    by_contra! h
    have hz' : ν.real D = 0 := by rw [Measure.real, nonpos_iff_eq_zero.mp h]; simp
    rw [hz', mul_zero] at hsmall
    exact (integral_nonneg_of_ae hn).not_gt hsmall
  obtain ⟨H,hmH,hH,hHD,herr⟩ := conditional_cell (hW.trans hZ) hmD hr hn hsmall
  obtain ⟨A,B,ha,hb,had,hbh,hAB,hclose⟩ := reference_cell (hW.trans hZ)
    (hZ _ (hW _ hmD)) hpos hmH hH hp hi hk hz hphase hQ he
  obtain ⟨a,hai,hpos'⟩ := fix_colour hAB had (hd.palette_support hc I δ)
  let A' := A ∩ {v | C v = a}
  have ha' : MeasurableSet A' := ha.inter (measurableSet_eq_fun hc measurable_const)
  have hc' : ∀ᵐ t ∂J.law, t ∈ block A' B → |u a (mid t) - u a (right t)| ≤ ε := by
    filter_upwards [hclose] with t ht h
    exact ht ⟨h.1.1,h.2⟩ a
  have hl : ∀ v ∈ B, δ ≤ d a v := fun _ hv => (hHD (hbh hv)).1 a hai
  have he' : ∀ v ∈ B, (ν[R | W]) v ≤ ε := fun v hv => herr v (hbh hv)
  have hbound := block_energy hW hZ hs hd hc ha' hb a hδ.le hl hr he'
    (le_discrepancy p u a) (hint a) hc'
  have hmass : 0 < J.law.real (block A' B) :=
    ENNReal.toReal_pos hpos'.ne' (measure_ne_top _ _)
  exact ⟨a,hproj.positive hZ hc ha' (hZ _ (hW _ hb)) (fun _ h => h.2)
    ((mul_pos (sub_pos.mpr hgap) hmass).trans_le hbound)⟩

end Pythagorean.Reference

