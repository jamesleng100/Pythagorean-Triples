import Pythagorean.FrameShape

/-!
# A typical link is a frame from the first to the second position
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


variable {k ψ} {y : Three A.X} {U : D →* (k.V ≃ᵢ k.V)}

def Coherent (k : Kind A P) (ψ : Space A → k.V) (U : D →* (k.V ≃ᵢ k.V)) (x : A.X) :=
  ∀ q c, k.present x c → ψ (⟨A.T.T q x⟩,k.advance q x c) = U q (ψ (⟨x⟩,c))

theorem Regular.orbit (h : k.Regular y) (l : Position)
    (hc : k.Coherent ψ U (l.view y)) (q : D) {t : Tuple} (ht : k.matched y t) :
    k.orbitPoint ψ l q y t = U q (ψ (project l (y,t))) :=
  hc q _ (k.matched_view h.typical ht l)

theorem Regular.chart (h : k.Regular y) (hr : k.Rigid ψ y)
    (hl : k.Coherent ψ U (left y)) (hm : k.Coherent ψ U (mid y)) :
    k.Chart ψ (k.origin ψ U (left y)) (mid y) (k.via y .second) := by
  have hh (i : k.Labels (left y)) := h.chosen (i := .first) (c := i.val) i.property
  refine ⟨fun i => k.matched_view h.typical (hh i).1 .second,?_,?_,?_,?_⟩
  · intro i j he
    have ht := congrArg (k.partner .second .first y) he
    apply Subtype.ext
    exact (h.back (i := .first) i.property .second).symm.trans
      (ht.trans (h.back (i := .first) j.property .second))
  · intro c hc
    obtain ⟨t,ht,he⟩ := h.fill .second hc
    refine ⟨⟨_,k.matched_view h.typical ht .first⟩,?_⟩
    change Position.second.view (k.complete .first y (Position.first.view t)) = c
    rw [h.returns ht,he]
  · have he := same_of_matches (a := Components.Order.natural)
      (f := linesOf A (Subtype.val (p := k.present (left y))))
      (g := linesOf A (k.via y .second)) (h := linesOf A (k.via y .third))
      h.pairs h.partners
    exact he.kernel_eq.symm
  intro q r i j
  have he := (hr.test h (hh i).1 (hh j).1 q r).2
  rw [h.orbit .first hl q (hh i).1,h.orbit .first hl r (hh j).1,
    h.orbit .second hm q (hh i).1,h.orbit .second hm r (hh j).1] at he
  simp only [project,(hh i).2,(hh j).2] at he
  exact he.symm

theorem Chart.aligned {x z : A.X} {b : Pattern I k.V} {f : I → Name}
    (h : k.Chart ψ b x f) (he : k.Aligned ψ x z) : k.Chart ψ b z f := by
  have hv : k.values ψ z f = k.values ψ x f := funext fun i => (he.vectors _ (h.into i)).symm
  exact ⟨fun i => (he.labels _).mp (h.into i),h.inj,fun c hc => h.onto c ((he.labels c).mpr hc),
    by rw [← he.same]; exact h.relation,by rw [hv]; exact h.distances⟩

variable (k) (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)

theorem coherent (r : Represents k.ζ (k.M hs hp hc) ψ) :
    ∀ᵐ x ∂A.μ, k.Coherent ψ (k.U hs hp hc) x := ae_all_iff.mpr (k.vector_time hs hp hc r)

theorem link_ae (r : Represents k.ζ (k.M hs hp hc) ψ) :
    ∀ᵐ y ∂k.weighted, k.lines.Full (left y) ∧ k.lines.Full (mid y) ∧
      k.Chart ψ (k.origin ψ (k.U hs hp hc) (left y)) (mid y) (k.via y .second) := by
  have h := k.weighted_compatible hs hp hc
  have ht (i : Position) := (h.marginal i).quasiMeasurePreserving.ae (k.coherent hs hp hc r)
  filter_upwards [h.regular,k.rigid hs hp hc r,ht .first,ht .second] with y hy hr hl hm
  exact ⟨hy.full .first,hy.full .second,hy.chart hr hl hm⟩

end Kind
end Pythagorean.Codes

