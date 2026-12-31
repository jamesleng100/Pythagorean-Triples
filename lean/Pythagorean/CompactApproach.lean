import Pythagorean.Least

/-!
# Compact rotations are contained in the least factor

Separate compact subsets of a set and its complement by a continuous
function. A finite net of translates of this function approximates
every translated indicator up to the same error in measure.
-/

noncomputable section

namespace Pythagorean.Relative

open Set Filter MeasureTheory TopologicalSpace
open scoped symmDiff ENNReal

variable {X : Type} [MetricSpace X] [CompactSpace X] [m : MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {A : Set X} {ε : ℝ}

theorem continuous_cut (ha : MeasurableSet A) (he : 0 < ε) :
    ∃ (f : C(X, ℝ)) (E : Set X), MeasurableSet E ∧ μ.real E < ε ∧
      ∀ x ∉ E, (x ∈ A → f x = 1) ∧ (x ∉ A → f x = 0) := by
  let δ := ENNReal.ofReal (ε/2)
  have hd : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K,hK,hk,h₁⟩ := ha.exists_isClosed_sdiff_lt (measure_ne_top μ _) hd.ne'
  obtain ⟨F,hF,hf,h₂⟩ := ha.compl.exists_isClosed_sdiff_lt (measure_ne_top μ _) hd.ne'
  obtain ⟨f,hf₀,hf₁,_⟩ := exists_continuous_zero_one_of_isClosed hf hk
    (Set.disjoint_left.mpr fun _ hx hy => hF hx (hK hy))
  refine ⟨f,(A \ K) ∪ (Aᶜ \ F),(ha.diff hk.measurableSet).union (ha.compl.diff hf.measurableSet),
    (measureReal_union_le _ _).trans_lt ?_,?_⟩
  · have hh := add_lt_add (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top |>.mpr h₁)
      (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top |>.mpr h₂)
    rwa [show δ = ENNReal.ofReal (ε/2) from rfl,ENNReal.toReal_ofReal (by positivity),add_halves] at hh
  · intro x hx
    exact ⟨fun h => hf₁ (by by_contra hn; exact hx (Or.inl ⟨h,hn⟩)),
      fun h => hf₀ (by by_contra hn; exact hx (Or.inr ⟨h,hn⟩))⟩

theorem finite_translates (τ : X → X → X) (ht : Continuous (Function.uncurry τ))
    (ha : MeasurableSet A) (he : 0 < ε) :
    ∃ (I : Type) (_ : Finite I) (E : I → Set X) (j : X → I), (∀ i, MeasurableSet (E i)) ∧
      ∀ g, MeasurePreserving (τ g) μ μ → μ.real ((τ g ⁻¹' A) ∆ E (j g)) < ε := by
  classical
  obtain ⟨f,B,hB,hμ,hf⟩ := continuous_cut (μ := μ) ha he
  have hc := uniformContinuous_of_compact (f.continuous.comp ht)
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuous_iff.mp hc (1/2) (by norm_num)
  obtain ⟨s,_,hs,hcover⟩ := finite_cover_balls_of_compact
    (show IsCompact (univ : Set X) from isCompact_univ) hδ
  have h (x : X) : ∃ y : s, dist x y.val < δ := by
    obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    exact ⟨⟨y,hy⟩,hh⟩
  choose j hj using h
  let E := fun i : s => {x | (1:ℝ)/2 < f (τ i.val x)}
  refine ⟨s,hs.to_subtype,E,j,?_,?_⟩
  · intro i
    have hτ : Continuous (τ i.val) := ht.comp (continuous_const.prodMk continuous_id)
    exact measurableSet_lt measurable_const (f.continuous.comp hτ).measurable
  · intro g hg
    have hsub : ((τ g ⁻¹' A) ∆ E (j g)) ⊆ τ g ⁻¹' B := by
      intro x hx
      by_contra hn
      have h₀ := hf (τ g x) hn
      have hh : dist (g,x) ((j g).val,x) < δ := by
        simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hj g
      have hh' : dist (f (τ g x)) (f (τ (j g).val x)) < 1/2 := hc' hh
      rw [Real.dist_eq,abs_lt] at hh'
      rcases hx with ⟨ha',he'⟩ | ⟨he',ha'⟩
      · exact he' (show (1:ℝ)/2 < f (τ (j g).val x) by linarith [h₀.1 ha'])
      · exact (not_lt.mpr (show f (τ (j g).val x) ≤ 1/2 by linarith [h₀.2 ha'])) he'
    apply (measureReal_mono hsub).trans_lt
    unfold Measure.real
    rw [hg.measure_preimage hB.nullMeasurableSet]
    exact hμ

def CompactAction (T : Action μ) : Prop :=
  ∃ (τ : X → X → X) (η : D → X), Continuous (Function.uncurry τ) ∧ ∀ q, T.T q = τ (η q)

theorem CompactAction.all {S : Action μ} (h : CompactAction S) (w : ℕ → Weights)
    (ha : MeasurableSet A) : MeasurableSet[least S w] A := by
  obtain ⟨τ,η,hτ,hη⟩ := h
  apply (least_closed S w).2.2
  refine ⟨ha,?_⟩
  intro ε he
  obtain ⟨I,hI,E,j,hE,hj⟩ := finite_translates (μ := μ) τ hτ ha he
  refine ⟨I,hI,Eventually.of_forall fun N => ⟨E,fun p _ => j (η (legRatio p)),hE,?_,?_⟩⟩
  · intro p i
    by_cases heq : j (η (legRatio p)) = i <;> simp [heq]
  · let e := fun p => μ.real ((S.T (legRatio p) ⁻¹' A) ∆ E (j (η (legRatio p))))
    have hh (p : Param) : e p < ε := by
      unfold e
      rw [hη]
      exact hj _ (by rw [← hη]; exact S.preserves _)
    change (w N).mean e < ε
    obtain ⟨p,hp,hm⟩ := Finset.exists_max_image (w N).shapes e
      (show (w N).shapes.Nonempty from by
        by_contra hn
        have h₀ := (w N).total
        simp [Finset.not_nonempty_iff_eq_empty.mp hn] at h₀)
    apply lt_of_le_of_lt _ (hh p)
    calc
      (w N).mean e ≤ (w N).mean (fun _ => e p) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hm q hq) ENNReal.toReal_nonneg
      _ = e p := Weights.mean_const _ _

end Pythagorean.Relative
