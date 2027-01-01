import Pythagorean.FrameBook
import Pythagorean.FrameSupport

/-!
# Choose the reference vectors at a typical point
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

structure Based where
  sparse : Sparse b.v
  near : ∀ i j : I, ∀ ε > (0:ℝ),
    A.μ {x | dist (d.v x i) (b.v i) < ε ∧ dist (d.v x j) (b.v j) < ε} ≠ 0
  move : D → b.symmetries
  cover : ∀ᵐ x ∂A.μ, ∀ i : I, ∀ ε > (0:ℝ),
    ∃ q, dist (d.v x i) (b.U q (b.v ((move q).val i))) < ε

def rebase (a : A.X) (ha : d.Good a) : k.Book ψ {b with v := d.v a} where
  f := d.f
  meas := d.meas
  strong := d.strong
  coherent := d.coherent
  advances := d.advances
  pure := d.pure
  sparse_at := d.sparse_at
  charts := by
    filter_upwards [d.charts] with x hx
    exact ⟨hx.into,hx.inj,hx.onto,hx.relation,hx.distances.compare ha.1.distances⟩

include d in
theorem anchor [Countable I] : ∃ (b' : Pattern I k.V) (e : k.Book ψ b'), Nonempty e.Based := by
  letI := k.separable
  have hv : ∀ᵐ x ∂A.μ, Visits d.v x :=
    basic_visits fun i => (d.meas_vector i).mono A.closed.1
  obtain ⟨a,ha,ht,hs,hv'⟩ := (d.good.and (d.good_times.and (d.sparse.and hv))).exists
  let b' := {b with v := d.v a}
  let e : k.Book ψ b' := d.rebase a ha
  have he (x : A.X) (hx : d.Good x) : e.Good x :=
    ⟨⟨hx.1.into,hx.1.inj,hx.1.onto,hx.1.relation,hx.1.distances.compare ha.1.distances⟩,hx.2⟩
  choose g hg using fun q => e.edge (he a ha) (he _ (ht q))
  refine ⟨b',e,⟨hs,fun i j _ h => near_pair hv' i j h,g,?_⟩⟩
  filter_upwards [hv] with x hx i ε hε
  obtain ⟨q,hq⟩ := single_cover hv' hx i hε
  refine ⟨q,?_⟩
  change dist (d.v x i) (b'.U q (e.v a ((g q).val i))) < ε
  rw [(hg q).2,dist_comm]
  exact hq

end Book

theorem anchored (k : Kind A P) (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) : ∃ (I : Type) (_ : Countable I) (ψ : Space A → k.V)
      (b : Pattern I k.V) (d : k.Book ψ b), Nonempty d.Based := by
  obtain ⟨ψ,r⟩ := k.vectors hs hp hc
  obtain ⟨a,f,ha,hf,ht⟩ := k.global_charts ψ hs hp hc r
  letI := k.label_countable ha
  let d : k.Book ψ (k.origin ψ (k.U hs hp hc) a) :=
    ⟨fun x i => f i x,hf,r.meas,ht,k.coherent hs hp hc r,k.advances hs hp hc,
      k.label_pure hs hp hc,k.discrete r⟩
  exact ⟨k.Labels a,inferInstance,ψ,d.anchor⟩

end Kind
end Pythagorean.Codes

