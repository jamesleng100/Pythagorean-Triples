import Pythagorean.FrameReturns
import Pythagorean.FramePositive
import Pythagorean.FrameMove

/-!
# Extend a positive family of frames by taking the first usable time
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)

open Relations Frames

variable {I : Type} (ψ : Space A → k.V)


variable (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)

theorem extend_charts {B : Set A.X} {b : Pattern I k.V} (hB : MeasurableSet[A.U] B)
    (hb : A.μ B ≠ 0) {f : I → A.X → Name} (hf : ∀ i, Measurable[A.U,inferInstance] (f i))
    (hh : ∀ᵐ x ∂A.μ, x ∈ B → k.Chart ψ b x (fun i => f i x))
    (hv : ∀ᵐ x ∂A.μ, k.Coherent ψ b.U x)
    (ha : ∀ q, ∀ᵐ x ∂A.μ, k.Advance q x) :
    ∃ F : I → A.X → Name, (∀ i, Measurable[A.U,inferInstance] (F i)) ∧
      ∀ᵐ x ∂A.μ, k.Chart ψ b x (fun i => F i x) := by
  obtain ⟨q,n,hn,he⟩ := timing hB hb
  let g (i : I) (j : ℕ) (x : A.X) := k.advance (q j)⁻¹ (A.T.T (q j) x) (f i (A.T.T (q j) x))
  have hg (i : I) (j : ℕ) : Measurable[A.U,inferInstance] (g i j) := by
    have ht : Measurable[A.U,A.U] (A.T.T (q j)) := A.closed.2.1 (q j)
    letI : MeasurableSpace A.X := A.U
    exact k.advance_meas (q j)⁻¹ ht ((hf i).comp ht)
  refine ⟨fun i x => g i (n x) x,fun i => by letI : MeasurableSpace A.X := A.U; exact choose_time (hg i) hn,?_⟩
  have hw (t : D) := (A.T.preserves t).quasiMeasurePreserving.ae ((hh.and hv).and (ha t⁻¹))
  filter_upwards [he,ae_all_iff.mpr hw,ae_all_iff.mpr ha] with x hx ht hu
  let t := q (n x)
  obtain ⟨⟨hc',hv'⟩,ha'⟩ := ht t
  have hr := (hc' hx).advance ha' (by rw [inv_inv,← A.T.mul,inv_mul_cancel,A.T.one]; exact hu t) hv'
  rw [← A.T.mul,inv_mul_cancel,A.T.one] at hr
  exact hr

theorem global_charts (r : Represents k.ζ (k.M hs hp hc) ψ) :
    ∃ (a : A.X) (f : k.Labels a → A.X → Name), k.lines.Full a ∧
      (∀ i, Measurable[A.U,inferInstance] (f i)) ∧
      ∀ᵐ x ∂A.μ, k.Chart ψ (k.origin ψ (k.U hs hp hc) a) x (fun i => f i x) := by
  obtain ⟨a,B,f,hh,hB,hb,hf,he⟩ := k.positive_charts ψ hs hp hc r
  obtain ⟨F,hF,ht⟩ := k.extend_charts ψ hB hb hf he (k.coherent hs hp hc r) (k.advances hs hp hc)
  exact ⟨a,F,hh,hF,ht⟩

include hs hp hc

theorem label_pure : ∀ᵐ x ∂A.μ,
    Relations.Pure (state A x) (linesOf A (Subtype.val (p := k.present x))) := by
  haveI := k.weighted_prob hs hp hc
  refine transfer_ae (k.weighted_marginal hs hp hc .first) ?_
  exact (k.weighted_compatible hs hp hc).regular.mono fun _ hy => hy.orthogonal

end Kind
end Pythagorean.Codes

