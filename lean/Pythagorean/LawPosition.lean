import Pythagorean.JoiningAction

/-!
# The three projections of a shape joining

In a two-slot test we allow an arbitrary event at one position, an
integrable function at another, and base events at all three.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set
open scoped Topology

inductive Position
  | first | second | third
  deriving DecidableEq

namespace Position

variable {X ι : Type} [m : MeasurableSpace X] {μ : Measure X}
  {T : Action μ} {u : ι → Weights} {F : Filter ι} {J : Joining μ}

def view : Position → Three X → X
  | first => left
  | second => mid
  | third => right

def scale : Position → Param → D
  | first => fun p => posNat p.first
  | second => fun p => posNat p.second
  | third => fun p => posNat p.third

def quot (i j : Position) (p : Param) := i.scale p / j.scale p

theorem marginal (i : Position) (J : Joining μ) : MeasurePreserving i.view J.law μ := by
  cases i
  · exact J.fst
  · exact J.snd
  · exact J.thd

theorem sample (i : Position) (T : Action μ) (p : Param) (x : X) :
    i.view (T.sample p x) = T.T (i.scale p) x := by cases i <;> rfl

theorem equivariant (i : Position) [F.NeBot] (h : WeightedLimit T u F J) (q : D) (x : Three X) :
    i.view (h.action.T q x) = T.T q (i.view x) := by cases i <;> rfl

theorem cut (i : Position) {A B C E : Set X}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (he : MeasurableSet E) :
    ∃ L M N, MeasurableSet L ∧ MeasurableSet M ∧ MeasurableSet N ∧
      i.view ⁻¹' E ∩ (A ×ˢ (B ×ˢ C)) = L ×ˢ (M ×ˢ N) := by
  cases i
  · refine ⟨_,_,_,he.inter ha,hb,hc,?_⟩
    ext t
    simp only [mem_preimage,mem_inter_iff,mem_prod,view,left]
    tauto
  · refine ⟨_,_,_,ha,he.inter hb,hc,?_⟩
    ext t
    simp only [mem_preimage,mem_inter_iff,mem_prod,view,mid]
    tauto
  · refine ⟨_,_,_,ha,hb,he.inter hc,?_⟩
    ext t
    simp only [mem_preimage,mem_inter_iff,mem_prod,view,right]
    tauto

theorem integral_limit [IsProbabilityMeasure μ] (i j : Position) (h : WeightedLimit T u F J)
    {A B C E : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (he : MeasurableSet E) {f : X → ℝ} (hf : Integrable f μ) :
    Tendsto (fun k => (u k).mean fun p =>
      ∫ x in T.sample p ⁻¹' (j.view ⁻¹' E ∩ (A ×ˢ (B ×ˢ C))), f (T.T (i.scale p) x) ∂μ)
      F (𝓝 (∫ t in j.view ⁻¹' E ∩ (A ×ˢ (B ×ˢ C)), f (i.view t) ∂J.law)) := by
  obtain ⟨L,M,N,hl,hm,hn,hcut⟩ := j.cut ha hb hc he
  rw [hcut]
  have ht : Tendsto (fun k => ∫ t in L ×ˢ (M ×ˢ N), f (i.view t) ∂((u k).joining T).law)
      F (𝓝 (∫ t in L ×ˢ (M ×ˢ N), f (i.view t) ∂J.law)) := by
    refine Joining.test_slot (fun K => i.marginal K) ?_ hf
    intro D hd
    obtain ⟨_,_,_,ha',hb',hc',hcut'⟩ := i.cut hl hm hn hd
    rw [hcut']
    exact h.boxes _ _ _ ha' hb' hc'
  have hi (p : Param) : Integrable (fun t => f (i.view t)) (μ.map (T.sample p)) := by
    have hp : MeasurePreserving (i.view ∘ T.sample p) μ μ := by
      rw [show i.view ∘ T.sample p = T.T (i.scale p) from funext (i.sample T p)]
      exact T.preserves _
    exact (T.sample_marginal p (i.marginal J).measurable hp).integrable_comp_of_integrable hf
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  have eq := (u k).setIntegral T (hl.prod (hm.prod hn)) hi
  simp only [sample] at eq
  exact eq

end Position
end Pythagorean

