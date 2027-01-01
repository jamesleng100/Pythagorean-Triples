import Pythagorean.FrameLink
import Pythagorean.FrameSource

/-!
# A measurable family of frames on a positive event of the smaller base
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


theorem label_countable {x : A.X} (hx : k.lines.Full x) : Countable (k.Labels x) := by
  have h : {c | k.present x c} ⊆ Set.range (fun n => k.L n x) := fun c hc => hx c hc
  exact ((Set.countable_range _).mono h).to_subtype

variable (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)

theorem positive_charts (r : Represents k.ζ (k.M hs hp hc) ψ) :
    ∃ (a : A.X) (B : Set A.X) (f : k.Labels a → A.X → Name), k.lines.Full a ∧
      MeasurableSet[A.U] B ∧ A.μ B ≠ 0 ∧ (∀ i, Measurable[A.U,inferInstance] (f i)) ∧
      ∀ᵐ x ∂A.μ, x ∈ B → k.Chart ψ (k.origin ψ (k.U hs hp hc) a) x (fun i => f i x) := by
  haveI := k.weighted_prob hs hp hc
  obtain ⟨Y,m,hy,π,hπ,hrec⟩ := k.record_exists ψ r.meas
  letI : MeasurableSpace Y := m
  haveI : StandardBorelSpace Y := hy
  have hl : Measurable (left : Three A.X → A.X) := view_meas .first
  have hm : Measurable (mid : Three A.X → A.X) := view_meas .second
  have ha : k.weighted.map (fun w => (left w,mid w)) ≪ A.μ.prod A.μ := by
    have ht : MeasurePreserving (fun w => (left w,mid w)) (A.triple P).law (A.μ.prod A.μ) :=
      first_two (A.lim P) hp hs A.ergodic
    rw [← ht.map_eq]
    exact k.weighted_ac.map ht.measurable
  obtain ⟨a,S,F,hS,hpos,hF,hgood⟩ :=
    common_source hl hm ha (hπ.mono A.closed.1 le_rfl) (k.link_ae hs hp hc r)
  have hf : k.lines.Full a := by
    have hn : (π ⁻¹' S).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro he
      exact hpos (by rw [he,measure_empty])
    obtain ⟨x,hx⟩ := hn
    obtain ⟨he,_,hh,_,_⟩ := hgood (π x) hx
    rwa [he] at hh
  let f (i : k.Labels a) (x : A.X) := k.partner .first .second (F (π x)) i.val
  refine ⟨a,π ⁻¹' S,f,hf,hπ hS,hpos,fun i => ?_,?_⟩
  · letI : MeasurableSpace A.X := A.U
    exact k.partner_meas .first .second (hF.comp hπ) measurable_const
  filter_upwards [k.line_cover] with x hx hb
  obtain ⟨he,ht,_,hg,hc'⟩ := hgood (π x) hb
  have hw := hc'.aligned (hrec _ _ hg hx ht)
  have aux (t : Three A.X) (z : A.X) (he : left t = z)
      (h : k.Chart ψ (k.origin ψ (k.U hs hp hc) (left t)) x (k.via t .second)) :
      k.Chart ψ (k.origin ψ (k.U hs hp hc) z) x
        (fun i => k.partner .first .second t i.val) := by
    subst z
    exact h
  exact aux _ _ he hw

end Kind
end Pythagorean.Codes

