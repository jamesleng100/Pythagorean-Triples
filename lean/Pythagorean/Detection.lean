import Pythagorean.Visibility

/-!
# Detecting a surviving middle test by a single phase

Only the labels occurring in transported lists are retained. One
nonzero coefficient at such a label contradicts centring over the
retained factor. The test on the phase may have arbitrary base dependence.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory MeasurableSpace Set Filter
open scoped Topology

variable {Y G ι : Type} {U Z : MeasurableSpace Y} [m : MeasurableSpace Y] {μ : Measure Y}
  [IsProbabilityMeasure μ] {T : Action μ} {u : ι → Weights} {P : Ultrafilter ι}
  [CommGroup G] [b : MeasurableSpace G]

abbrev onePhase (U : MeasurableSpace Y) (φ : Y → G) : MeasurableSpace Y :=
  U ⊔ b.comap φ

theorem Centered.annihilates {f g : Y → ℝ} (hc : Centered μ Z f) (hz : Z ≤ m)
    (hf : Integrable f μ) (hg : Measurable[Z,inferInstance] g) (hi : Integrable (g*f) μ) :
    (∫ y, g y * f y ∂μ) = 0 := by
  have he := condExp_mul_of_stronglyMeasurable_left hg.stronglyMeasurable hi hf
  change (∫ y, (g*f) y ∂μ) = 0
  rw [← integral_condExp hz]
  apply integral_eq_zero_of_ae
  filter_upwards [he,hc.condExp_zero hz hf] with y hy hz'
  rw [hy,Pi.mul_apply,hz',mul_zero]
  rfl

omit [IsProbabilityMeasure μ] in
theorem Visible.one (T : Action μ) (U : MeasurableSpace Y) :
    Visible (m := m) T (fun _ => (1 : G)) U := by
  let _ : MeasurableSpace Y := m
  let φ := fun _ : Y => fun _ : Fin 1 => (1:G)
  let τ := fun _ : D => fun _ : Y => (1 : Equiv.Perm (Fin 1))
  let c := fun _ : ℕ => φ
  have hs : SquareList T φ (fun n => τ (posNat n)) c U :=
    ⟨fun _ => (show Measurable[U,inferInstance] (fun _ : Y => fun i : Fin 1 => i) from
      measurable_const),fun _ => measurable_const,fun _ _ =>
      Eventually.of_forall fun _ _ => by simp [φ,c]⟩
  refine ⟨⟨1,φ,τ,c,measurable_const,fun _ => measurable_const,hs,
    Eventually.of_forall fun _ => rfl,fun _ _ => Eventually.of_forall fun _ => ?_⟩,
    0,fun _ => rfl⟩
  simp [τ]

/-- Failure of cancellation with measurable tests on the outside slots. -/
def Survives (T : Action μ) (u : ι → Weights) (P : Ultrafilter ι) (f : Y → ℝ) : Prop :=
  ∃ A C : Set Y, MeasurableSet A ∧ MeasurableSet C ∧
    ¬ Tendsto (fun i => (u i).mean fun p =>
      ∫ y in T.sample p ⁻¹' (A ×ˢ (univ ×ˢ C)), f (T.T (posNat p.second) y) ∂μ)
      (P : Filter ι) (𝓝 0)

def Detects (T : Action μ) (u : ι → Weights) (P : Ultrafilter ι)
    (F : ℕ → Y → G) (U : MeasurableSpace Y) : Prop :=
  letI : MeasurableSpace Y := m
  ∀ f : Y → ℝ, Integrable f μ → Centered μ U f → (∀ᵐ y ∂μ, |f y| ≤ 1) →
    Survives T u P f → ∃ i, Visible T (F i) U ∧ ¬ Centered μ (onePhase U (F i)) f

omit m [CommGroup G] in
theorem onePhase_le (F : ℕ → Y → G) (i : ℕ) : onePhase U (F i) ≤ phaseFactor U F := by
  let h := fun y i => F i y
  have hm : Measurable[phaseFactor U F,inferInstance] h :=
    Measurable.of_comap_le le_sup_right
  exact sup_le le_sup_left ((measurable_pi_apply i).comp hm).comap_le

omit [IsProbabilityMeasure μ] in
theorem Detects.cancels {F : ℕ → Y → G} (h : Detects T u P F U) :
    ∃ Φ : ℕ → Y → G, (∀ i, Visible T (Φ i) U) ∧ SlotCancellation T u P (phaseFactor U Φ) := by
  classical
  let Φ := fun i => if Visible T (F i) U then F i else fun _ => 1
  refine ⟨Φ,?_,?_⟩
  · intro i
    by_cases he : Visible T (F i) U
    · simpa only [Φ,if_pos he] using he
    · simpa only [Φ,if_neg he] using (Visible.one (G := G) T U)
  · intro A C ha hc f hf hz hb
    by_contra hn
    have hu : U ≤ phaseFactor U Φ := le_sup_left
    obtain ⟨i,hi,hc'⟩ := h f hf (fun L hL => hz L (hu L hL)) hb ⟨A,C,ha,hc,hn⟩
    have he : onePhase U (F i) ≤ phaseFactor U Φ := by
      have hle := onePhase_le (U := U) Φ i
      rwa [show Φ i = F i from if_pos hi] at hle
    exact hc' (fun L hL => hz L (he L hL))

end Pythagorean
