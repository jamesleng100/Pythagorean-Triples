import Pythagorean.FrameLaws
import Pythagorean.LinePairCriterion

/-!
# The transport object required by the projection criterion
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



variable {k ψ} {b : Pattern I k.V}

namespace Book

variable (d : k.Book ψ b)

open Lines Pattern

variable {d} {p : b.Pins} {a : p.Approximation}

theorem transport [Countable I] (ha : d.Adjusted p a) (hs : Sparse b.v) :
    ∃ t : Lines.Transport A, ∀ z : p.Z, ∃ v : t.A, t.F v = d.phase p z := by
  obtain ⟨l⟩ := lift ha
  obtain ⟨F,hF⟩ := l.near ha
  letI : Countable p.Z := p.lift_countable
  letI : MeasurableSpace p.Z := ⊤
  letI : MeasurableSingletonClass p.Z := ⟨fun _ => trivial⟩
  letI : CommGroup p.Q := p.comm
  letI : Countable p.Q := p.countable
  let t : Lines.Transport A := {
    A := p.Z, H := p.L, Λ := p.Q
    σ := p.proj, γ := a.γ, R := p.R, L := F
    h := l.h, F := d.phase p
    line := l.law, zero := d.zero p
    onto := p.onto, small := p.small_kernel hs
    near := hF, one := l.one, mul := l.mul }
  exact ⟨t,fun z => ⟨z,rfl⟩⟩

end Book

end Kind
end Pythagorean.Codes

