import Pythagorean.ExtractSurvival

/-!
# Returning from a complex integral to the real pair signal
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

variable {f g : X → ℂ} {C : Set X} {J : Joining μ}

theorem rotate (J : Joining μ) (hC : MeasurableSet C) (hf : Disk m f) (hg : Disk m g)
    (c : ℂ) (hc : ‖c‖ ≤ 1) :
    trilinear J f g (C.indicator (fun _ => c)) = (form J.law C f g * c).re := by
  have ht : Disk m (C.indicator (fun _ => c)) :=
    (show Disk m (fun _ : X => c) from ⟨measurable_const,fun _ => hc⟩).cut hC
  have hi : Integrable (fun y => f (left y) * (g (mid y) * C.indicator (fun _ => c) (right y)))
      J.law := ((hf.comp J.fst.measurable).mul
        ((hg.comp J.snd.measurable).mul (ht.comp J.thd.measurable))).integrable
  refine (integral_re hi).trans (congrArg Complex.re ?_)
  rw [form,← integral_mul_const,← integral_indicator (J.thd.measurable hC)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases h : right y ∈ C <;> simp [h,mul_assoc]

theorem choose_third (hC : MeasurableSet C) (hf : Disk m f) (hg : Disk m g)
    (hn : form J.law C f g ≠ 0) : ∃ k, Disk m k ∧ trilinear J f g k ≠ 0 := by
  by_contra! h
  have he (c : ℂ) (hc : ‖c‖ ≤ 1) : (form J.law C f g * c).re = 0 := by
    rw [← rotate J hC hf hg c hc]
    exact h _ ((show Disk m (fun _ : X => c) from ⟨measurable_const,fun _ => hc⟩).cut hC)
  apply hn
  apply Complex.ext
  · simpa using he 1 (by simp)
  simpa [Complex.mul_re] using he Complex.I (by simp)

theorem Piece.value_eq (s : Piece μ hu) :
    s.value = fun x => flag s.S x * (s.φ x:ℂ) := by
  funext x
  by_cases hx : x ∈ s.S <;> simp [value,flag,hx]

variable {ι : Type} {P : Filter ι} [P.NeBot] {u : ι → Weights} {T : Action μ}

theorem pair_signal (h : WeightedLimit T u P J) (hi : T.Invariant U)
    (s t : Piece μ hu) (hC : MeasurableSet C) (hn : form J.law C s.value t.value ≠ 0) :
    PairSignal T u P s.φ t.φ U := by
  obtain ⟨k,hk,ht⟩ := choose_third hC s.disk t.disk hn
  rw [s.value_eq,t.value_eq] at ht
  exact pair_signal_of_joining h hu hi s.meas t.meas (flag_disk s.known) (flag_disk t.known) hk ht

end Pythagorean.Extraction

