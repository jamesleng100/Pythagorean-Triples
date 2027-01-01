import Pythagorean.LawCorrelations
import Pythagorean.LawAbove
import Pythagorean.SquareStability
import Pythagorean.LiftTest

/-!
# Preserving a conditional law under relative closure

If the source is closed under approximation over its own base, the
conditional laws of its projection are unchanged on passing to the
least relatively closed enlargement in any covering system.
-/

noncomputable section

namespace Pythagorean

open Filter MeasureTheory Set Relative Spectrum

variable {ι X Y : Type} {U : MeasurableSpace X} {V W : MeasurableSpace Y}
  [m : MeasurableSpace X] [n : MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Y → X}
  {T : Action μ} {S : Action ν} {w : Family ι}

namespace RelativeSquare

theorem law_integral {f : X → ℝ} (hp : MeasurePreserving π ν μ) (hf : Integrable f μ)
    (hc : Centered μ U f) : (∫ y, (f ∘ π) y ∂ν) = 0 := by
  apply (integral_factor hp hf).trans
  simpa using hc univ MeasurableSet.univ

variable [StandardBorelSpace X] {A : Set Y}

theorem protect_bounded (hc : Family.ClosedFactor T w U) (hs : ScalarLimit w.u w.lim w.r)
    (hp : MeasurePreserving π ν μ) (he : ∀ q, ∀ᵐ y ∂ν, π (S.T q y) = T.T q (π y))
    (hw : W ≤ n) (hl : PreservesLaw ν μ π W U) (ha : Family.Approximable S w W A)
    {f : X → ℝ} (hf : Integrable f μ) (hz : Centered μ U f)
    (hL : ∃ L : ℝ, ∀ᵐ x ∂μ, |f x| ≤ L) :
    (∫ y in A, (f ∘ π) y ∂ν) = 0 := by
  obtain ⟨b,hb⟩ := bounded_rep hf hL
  have hc' : Centered μ U (⇑b.v) := fun B hB =>
    (integral_congr_ae (ae_restrict_of_ae hb)).trans (hz B hB)
  have ht := cost_zero T w hc.1 b hc hs hc'
  have hm := controlled_translates T w hc.1 b hp he hl
  have hi := hp.integrable_comp_of_integrable
    ((Lp.memLp b.v).integrable fact_one_le_two_ennreal.elim)
  have hh : ∃ L : ℝ, 0 < L ∧ ∀ᵐ y ∂ν, |(⇑b.v ∘ π) y| ≤ L :=
    ⟨_,b.positive,hp.quasiMeasurePreserving.ae b.bounded⟩
  refine (integral_congr_ae (ae_restrict_of_ae
    (show f ∘ π =ᵐ[ν] ⇑b.v ∘ π from hp.quasiMeasurePreserving.ae hb.symm))).trans ?_
  exact ha.majorized hw (MeasurePreserving.id ν)
    (fun _ => Eventually.of_forall fun _ => rfl) hi hh ht hm

theorem protect_integrable (hc : Family.ClosedFactor T w U) (hs : ScalarLimit w.u w.lim w.r)
    (hp : MeasurePreserving π ν μ) (he : ∀ q, ∀ᵐ y ∂ν, π (S.T q y) = T.T q (π y))
    (hw : W ≤ n) (hl : PreservesLaw ν μ π W U) (ha : Family.Approximable S w W A)
    {f : X → ℝ} (hf : Integrable f μ) (hz : Centered μ U f) :
    (∫ y in A, (f ∘ π) y ∂ν) = 0 := by
  by_contra hn
  obtain ⟨g,hg,hg₀,hL,herr⟩ := hz.approximate hc.1 hf (norm_pos_iff.mpr hn)
  have heq := protect_bounded hc hs hp he hw hl ha hg hg₀ hL
  have h₁ := hp.integrable_comp_of_integrable hf
  have h₂ := hp.integrable_comp_of_integrable hg
  have hh := (norm_integral_le_integral_norm
    (μ := ν.restrict A) (fun y => (f ∘ π) y - (g ∘ π) y)).trans
    (setIntegral_le_integral (h₁.sub h₂).norm (Eventually.of_forall fun _ => norm_nonneg _))
  rw [integral_sub h₁.integrableOn h₂.integrableOn,heq,sub_zero] at hh
  exact herr.not_ge (hh.trans_eq (integral_factor hp (hf.sub hg).norm))

end RelativeSquare

theorem Relative.PreservesLaw.enlarge [StandardBorelSpace X]
    (hl : PreservesLaw ν μ π V U)
    (hc : Family.ClosedFactor T w U) (hs : ScalarLimit w.u w.lim w.r)
    (hp : MeasurePreserving π ν μ) (he : ∀ q, ∀ᵐ y ∂ν, π (S.T q y) = T.T q (π y))
    (hv : V ≤ n) (hi : S.Invariant V) :
    PreservesLaw ν μ π (Family.above S w V) U := by
  let H : Set (Y → ℝ) := {g | ∃ f : X → ℝ, Integrable f μ ∧ Centered μ U f ∧ g = f ∘ π}
  have hh : ∀ g ∈ H, Integrable g ν ∧ (∫ y, g y ∂ν) = 0 := by
    rintro _ ⟨f,hf,hz,rfl⟩
    exact ⟨hp.integrable_comp_of_integrable hf,RelativeSquare.law_integral hp hf hz⟩
  have hv' : V ∈ admissible S ν id H := by
    refine ⟨hv,hi,?_⟩
    rintro A ha _ ⟨f,hf,hz,rfl⟩
    exact hl f hf hz A ha
  have hW : Separated ν id H (Family.above S w V) := by
    refine Family.separated_over measurable_id hh hv' ?_
    rintro W hW _ A ha _ ⟨f,hf,hz,rfl⟩
    let _ : MeasurableSpace Y := n
    have hpres : PreservesLaw ν μ π W U :=
      fun g hg hg₀ B hB => hW.2.2 B hB _ ⟨g,hg,hg₀,rfl⟩
    exact RelativeSquare.protect_integrable hc hs hp he hW.1 hpres ha hf hz
  exact fun f hf hz A ha => hW A ha _ ⟨f,hf,hz,rfl⟩

end Pythagorean

