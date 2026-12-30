import Pythagorean.ExtractList

/-!
# Intersecting a finite normalized orbit with the integral labels
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter

variable {Y E G : Type} {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  [MeasurableSpace E] [MeasurableSingletonClass E] {μ : Measure Y} {T : Action μ}
  {a : D → Y → Equiv.Perm E} {v : E} {M : Set E}

/-- A uniform finite pool for the inverse normalized images, modulo
    a separate null set at each rational time. -/
def FiniteOrbit (μ : Measure Y) (a : D → Y → Equiv.Perm E) (v : E) : Prop :=
  ∃ L : Finset E, ∀ q, ∀ᵐ y ∂μ, (a q y).symm v ∈ L

def IntegralLabels (μ : Measure Y) (a : D → Y → Equiv.Perm E) (M : Set E) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᵐ y ∂μ, ∀ z ∈ M, a (posNat k) y z ∈ M

theorem FiniteOrbit.family (ho : FiniteOrbit μ a v) (ha : Transport T a U)
    (hi : IntegralLabels μ a M) (hv : v ∈ M) :
    ∃ I : Y → Finset E, Family T a I U ∧ (∀ᵐ y ∂μ, v ∈ I y) ∧
      ∀ y, ∀ z ∈ I y, z ∈ M := by
  classical
  obtain ⟨L,hL⟩ := ho
  let I : Y → Finset E := fun y => L.filter (fun z => z ∈ M ∧ ∃ q, a q y z = v)
  have hI (y z) : z ∈ I y ↔ z ∈ L ∧ z ∈ M ∧ ∃ q, a q y z = v := Finset.mem_filter
  have hfull : ∀ᵐ y ∂μ, ∀ z, z ∈ M → (∃ q, a q y z = v) → z ∈ I y := by
    filter_upwards [ae_all_iff.mpr hL] with y hy z hz he
    refine (hI y z).mpr ⟨?_,hz,he⟩
    obtain ⟨q,hq⟩ := he
    rw [← (a q y).symm_apply_apply z, hq]
    exact hy q
  refine ⟨I,⟨ha,?_,?_⟩,?_,fun y z hz => ((hI y z).mp hz).2.1⟩
  · have hm := ha.measurable
    let _ : MeasurableSpace Y := U
    apply measurable_finset_iff.mpr
    intro z
    simp only [hI]
    apply Measurable.and measurable_const
    apply Measurable.and measurable_const
    exact Measurable.exists fun q => measurableSet_setOfPred.mp
      (measurableSet_eq_fun (hm q z) measurable_const)
  · intro k hk
    have hcomp := ae_all_iff.mpr (fun q : D => ha.compose (q / posNat k) (posNat k))
    filter_upwards [hcomp,hi k hk,(T.preserves (posNat k)).quasiMeasurePreserving.ae hfull]
      with y hc hh hf z hz
    obtain ⟨_,hm,q,hq⟩ := (hI y z).mp hz
    apply hf _ (hh z hm)
    refine ⟨q/posNat k,?_⟩
    rw [← hc q,div_mul_cancel,hq]
  · filter_upwards [ha.identity,hfull] with y hy hf
    exact hf _ hv ⟨1,hy v⟩

variable [Countable E] [IsProbabilityMeasure μ] [CommGroup G] [b : MeasurableSpace G]

theorem FiniteOrbit.extract (ho : FiniteOrbit μ a v) (ha : Transport T a U)
    (hi : IntegralLabels μ a M) (hv : v ∈ M) (hu : U ≤ m) (hinv : T.Invariant U)
    (he : Invariant.JointlyErgodic T.T μ)
    {F : E → Y → G} {c : ℕ → E → Y → G}
    (hf : ∀ z, Measurable (F z)) (hc : ∀ n z, Measurable[U,b] (c n z))
    (hlaw : ∀ n : ℕ, 0 < n → ∀ᵐ y ∂μ, ∀ z ∈ M,
      F (a (posNat n) y z) (T.T (posNat n) y) = c n z y * F z y ^ (n^2)) :
    ∃ (L : PhaseList U T G) (j : Fin L.size), ∀ y, L.φ y j = F v y := by
  obtain ⟨I,hI,hv',hM⟩ := ho.family ha hi hv
  refine hI.extract hu hinv he hv' hf hc ?_
  intro n hn
  filter_upwards [hlaw n hn] with y hy z hz
  exact hy _ (hM y z hz)

end Pythagorean.Labels
