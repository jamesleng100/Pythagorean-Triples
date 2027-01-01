import Pythagorean.FrameChange
import Pythagorean.FrameGlobal
import Pythagorean.FrameGaps

/-!
# Measurable families of frames and pullback permutations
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



structure Book (b : Pattern I k.V) where
  f : A.X → I → Name
  meas : ∀ i, Measurable[A.U,inferInstance] (fun x => f x i)
  strong : StronglyMeasurable ψ
  charts : ∀ᵐ x ∂A.μ, k.Chart ψ b x (f x)
  coherent : ∀ᵐ x ∂A.μ, k.Coherent ψ b.U x
  advances : ∀ q, ∀ᵐ x ∂A.μ, k.Advance q x
  pure : ∀ᵐ x ∂A.μ, Relations.Pure (state A x) (linesOf A (Subtype.val (p := k.present x)))
  sparse_at : ∀ᵐ x ∂A.μ, Sparse (k.attached ψ x)

variable {k ψ} {b : Pattern I k.V}

namespace Book

variable (d : k.Book ψ b)

def v (x : A.X) := k.values ψ x (d.f x)

def Good (x : A.X) :=
  k.Chart ψ b x (d.f x) ∧ k.Coherent ψ b.U x ∧ ∀ q, k.Advance q x

theorem good : ∀ᵐ x ∂A.μ, d.Good x :=
  d.charts.and (d.coherent.and (ae_all_iff.mpr d.advances))

theorem good_times : ∀ᵐ x ∂A.μ, ∀ q, d.Good (A.T.T q x) :=
  ae_all_iff.mpr fun q => (A.T.preserves q).quasiMeasurePreserving.ae d.good

theorem edge {x : A.X} {q : D} (hx : d.Good x) (ht : d.Good (A.T.T q x)) :
    ∃ g : b.symmetries, (∀ i, k.advance q x (d.f x (g.val i)) = d.f (A.T.T q x) i) ∧
      ∀ i, b.U q (d.v x (g.val i)) = d.v (A.T.T q x) i := by
  obtain ⟨g,hg⟩ := hx.1.pull ht.1 (hx.2.2 q) (ht.2.2 q⁻¹) hx.2.1
  refine ⟨g,hg,fun i => ?_⟩
  change b.U q (ψ (⟨x⟩,d.f x (g.val i))) = ψ (⟨A.T.T q x⟩,d.f (A.T.T q x) i)
  rw [← hx.2.1 _ _ (hx.1.into (g.val i)),hg]

theorem sparse : ∀ᵐ x ∂A.μ, Sparse (d.v x) := by
  filter_upwards [d.charts,d.sparse_at] with x hx ht
  let a : I → k.Labels x := fun i => ⟨d.f x i,hx.into i⟩
  have hi : Function.Injective a := fun _ _ h => hx.inj (congrArg Subtype.val h)
  refine ⟨fun i => ht.1 (a i),fun v hv => ?_⟩
  obtain ⟨ε,hε,he⟩ := ht.2 v hv
  exact ⟨ε,hε,he.preimage hi.injOn⟩

theorem meas_vector (i : I) : StronglyMeasurable[A.U] (fun x => d.v x i) := by
  letI : MeasurableSpace A.X := A.U
  have hh : Measurable (fun x : A.X => (⟨x⟩ : Ground A)) := Ground.wrap_base
  exact d.strong.comp_measurable (hh.prodMk (d.meas i))

end Book

end Kind
end Pythagorean.Codes

