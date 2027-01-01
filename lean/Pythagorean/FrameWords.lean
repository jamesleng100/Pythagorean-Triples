import Pythagorean.FrameBook
import Pythagorean.FrameGroup
import Pythagorean.FramePhase

/-!
# Reading words of labels on the same fibre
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

open Lines

def read (w : FreeAbelianGroup I) (x : A.X) : Circle := word (linesOf A (d.f x)) w x

theorem read_meas (w : FreeAbelianGroup I) : Measurable (d.read w) := by
  let F (i : I) (x : A.X) := decode (d.f x i) x
  have hm (i : I) : Measurable (F i) :=
    compose_two (decode (X := A.X)) (decode_meas A.X) ((d.meas i).mono A.closed.1 le_rfl) measurable_id
  exact word_meas F w hm

variable [Countable I]

theorem read_state : ∀ᵐ x ∂A.μ, ∀ᵐ y ∂state A x, d.f y = d.f x := by
  have hm : Measurable[A.U,inferInstance] d.f := by
    letI : MeasurableSpace A.X := A.U
    exact measurable_pi_lambda _ d.meas
  exact known A.closed.1 hm

theorem flat_on :
    ∀ᵐ x ∂A.μ, ∀ w, Flat (state A x) (d.read w) ↔ w ∈ b.rel := by
  filter_upwards [d.charts,d.read_state] with x hx ht w
  rw [← hx.relation]
  change Flat (state A x) (d.read w) ↔ Flat (state A x) (word (linesOf A (d.f x)) w)
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    filter_upwards [ht,hc] with y hy hz
    rwa [← hy]
  rintro ⟨c,hc⟩
  refine ⟨c,?_⟩
  filter_upwards [ht,hc] with y hy hz
  rw [read,hy]
  exact hz

variable (p : b.Pins)

def phase (z : p.Z) := d.read (p.embed (p.rep z))

theorem phase_meas (z : p.Z) : Measurable (d.phase p z) := d.read_meas _

theorem zero (z : p.Z) (hz : z ≠ 0) : ZeroLine A.μ A.U (d.phase p z) := by
  apply zero_line A.closed.1 (d.phase_meas p z)
  filter_upwards [d.charts,d.read_state,d.pure] with x hx ht hu
  let w := p.embed (p.rep z)
  have he : phaseMean (state A x) (d.phase p z) =
      phaseMean (state A x) (word (linesOf A (d.f x)) w) := by
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    rw [phase,read,hy]
  rw [he]
  by_contra hn
  have hm : w ∈ Relations.kernel (state A x) (linesOf A (d.f x)) := hx.pure hu w hn
  rw [hx.relation] at hm
  exact hz ((p.rep_eq z).symm.trans ((p.factor_zero _).mpr hm))

theorem product_phase (z t : p.Z) :
    ∃ w : A.X → Circle, Measurable[A.U,inferInstance] w ∧ ∀ᵐ x ∂A.μ,
      d.phase p (z+t) x = w x * (d.phase p z x * d.phase p t x) := by
  let u := p.rep (z+t) - (p.rep z + p.rep t)
  have hr : p.embed u ∈ b.rel := (p.factor_iff _ _).mp (by rw [map_add,p.rep_eq,p.rep_eq,p.rep_eq])
  have hh := d.flat_on.mono fun x hx => (hx _).mpr hr
  obtain ⟨w,hw,he⟩ := base_phase A.closed.1 (d.read_meas _) hh
  refine ⟨w,hw,?_⟩
  filter_upwards [he] with x hx
  apply div_eq_iff_eq_mul.mp
  unfold read u at hx
  rw [map_sub,map_add,word_sub,word_add,Pi.div_apply,Pi.mul_apply] at hx
  exact hx

end Book

end Kind
end Pythagorean.Codes

