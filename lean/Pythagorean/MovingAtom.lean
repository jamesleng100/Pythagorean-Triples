import Pythagorean.HomAtom
import Pythagorean.FiniteMean

/-!
# Moving atoms for a homomorphism with infinite image

A finite torus projection may be chosen after fixing the target
bound. The location of the tested atom may vary with the weights.
-/

noncomputable section

namespace Pythagorean.CompactTest

open MeasureTheory Filter Set Function TopologicalSpace CompactCharacters Concentration
open scoped Topology

variable {ι G : Type} [CommGroup G] {P : Ultrafilter ι} {u : ι → Weights} {r : Param → D}

theorem small_singleton {n : ℕ} {X : Type} [CommGroup X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (η : D →* X) (μ : ProbabilityMeasure X)
    (hμ : ∀ q : D, MeasurePreserving (fun x => η q * x) (μ : Measure X) μ)
    (q : Fin n → D) (hi : Function.Injective (η ∘ q)) (x : X) :
    (n:ℝ) * (μ : Measure X).real {x} ≤ 1 := by
  let B := fun i => (fun y => η (q i) * y) ⁻¹' {x}
  have hd : Pairwise (Disjoint on B) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun z h₁ h₂ => hij (hi (mul_right_cancel (b := z) ?_))
    exact (show η (q i) * z = x from h₁).trans (show η (q j) * z = x from h₂).symm
  have hm (i) : MeasurableSet (B i) := (hμ (q i)).measurable (measurableSet_singleton _)
  have heq (i) : (μ : Measure X).real (B i) = (μ : Measure X).real {x} :=
    congrArg ENNReal.toReal ((hμ (q i)).measure_preimage
      (measurableSet_singleton x).nullMeasurableSet)
  have hb : (μ : Measure X).real (⋃ i, B i) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [measureReal_iUnion_fintype hd hm] at hb
  simpa only [heq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hb

theorem uniform_atoms (h : CompactTest u P r) (γ : D →* G) (hg : (range γ).Infinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (P : Filter ι), ∀ b : G, (u i).mean (fun p => flag (γ (r p) = b)) < ε := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  have : Infinite (range γ) := hg.to_subtype
  let f := Infinite.natEmbedding (range γ)
  choose q hq using fun i : Fin n => (f i.val).property
  have hi : Function.Injective (γ ∘ q) :=
    fun i j he => Fin.ext (f.injective (Subtype.ext ((hq i).symm.trans (he.trans (hq j)))))
  obtain ⟨χ,hχ⟩ := separate_list hi
  let X := Fin n × Fin n → Torus
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let η := χ.comp γ
  obtain ⟨μ,ht,hμ⟩ := h.invariant η
  let good := fun i b => (u i).mean (fun p => flag (γ (r p) = b)) < ε
  have hb (i) : ∃ b, good i b → ∀ y, good i y := by
    by_cases he : ∀ y, good i y
    · exact ⟨1,fun _ => he⟩
    push Not at he
    exact ⟨he.choose,fun h' => (he.choose_spec h').elim⟩
  choose b hb using hb
  obtain ⟨x,_,hx⟩ := isCompact_univ.ultrafilter_le_nhds (P.map fun i => χ (b i)) (by simp)
  have hx' : Tendsto (fun i => χ (b i)) P (𝓝 x) := hx
  have hl : (μ : Measure X).real {x} < ε := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    exact (small_singleton η μ hμ q hχ x).trans_lt ((div_lt_iff₀ hε).mp hn)
  obtain ⟨U,hU,ho,hu⟩ := Set.exists_isOpen_lt_of_lt (μ := (μ : Measure X)) {x}
    (ENNReal.ofReal ε) ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hl)
  obtain ⟨C,hc,hC,hcu⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds (hU (mem_singleton x)))
  have hm := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hC
  filter_upwards [hx'.eventually (eventually_mem_set.mpr hc),
    eventually_lt_of_limsup_lt (hm.trans_lt ((measure_mono hcu).trans_lt hu))] with i hi' hu'
  apply hb i
  have hh : (((u i).distribution (η ∘ r) : Measure X).real C) < ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hu'
  rw [Weights.distribution_real _ _ hC.measurableSet] at hh
  refine ((u i).mean_mono ?_).trans_lt hh
  intro p
  by_cases hp : γ (r p) = b i
  · have he : p ∈ (η ∘ r) ⁻¹' C := by change χ (γ (r p)) ∈ C; rwa [hp]
    rw [indicator_of_mem he]
    exact (flag_bounds _).2
  · rw [flag,if_neg hp]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

end Pythagorean.CompactTest

