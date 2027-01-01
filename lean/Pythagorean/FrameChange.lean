import Pythagorean.FrameMove

/-!
# Every change between two frames is a symmetry
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


namespace Pattern

variable {b : Pattern I V} {f g : I → V}

theorem change (hf : b.Fits f) (hg : b.Fits g) {p : Equiv.Perm I} (he : ∀ i, f (p i) = g i) :
    b.Fits (b.v ∘ p) := by
  intro q r i j
  change dist (b.U q (b.v (p i))) (b.U r (b.v (p j))) = _
  rw [← hf q r (p i) (p j),he,he,hg q r i j]

end Pattern
end Pythagorean.Frames

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)

open Relations Frames

variable {I : Type} (ψ : Space A → k.V)


variable {k ψ} {b : Pattern I k.V} {x : A.X} {f g : I → Name}

theorem Chart.permute (h : k.Chart ψ b x f) (h' : k.Chart ψ b x g) :
    ∃ p : b.symmetries, ∀ i, f (p.val i) = g i := by
  choose u hu using fun i => h.onto _ (h'.into i)
  have hi : Function.Injective u := by
    intro i j he
    exact h'.inj ((hu i).symm.trans ((congrArg f he).trans (hu j)))
  have hs : Function.Surjective u := by
    intro j
    obtain ⟨i,he⟩ := h'.onto _ (h.into j)
    exact ⟨i,h.inj ((hu i).trans he)⟩
  let p := Equiv.ofBijective u ⟨hi,hs⟩
  have he : f ∘ p = g := funext hu
  have hd : b.Fits (b.v ∘ p) :=
    Pattern.change h.distances h'.distances (fun i => congrArg (fun c => ψ (⟨x⟩,c)) (hu i))
  refine ⟨⟨p,hd,?_⟩,hu⟩
  intro w
  have hl : linesOf A f ∘ p = linesOf A g := by
    change linesOf A (f ∘ p) = _
    rw [he]
  rw [← h.relation]
  change Flat (state A x) (word (linesOf A f) (FreeAbelianGroup.map p w)) ↔ _
  rw [word_map,hl,h.relation,← h'.relation]
  rfl

theorem Chart.pull {q : D} (h : k.Chart ψ b x f) (h' : k.Chart ψ b (A.T.T q x) g)
    (ha : k.Advance q x) (hb : k.Advance q⁻¹ (A.T.T q x)) (hc : k.Coherent ψ b.U x) :
    ∃ p : b.symmetries, ∀ i, k.advance q x (f (p.val i)) = g i :=
  (h.advance ha hb hc).permute h'

end Kind
end Pythagorean.Codes

