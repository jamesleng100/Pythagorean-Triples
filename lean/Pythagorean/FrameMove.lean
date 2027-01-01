import Pythagorean.FrameLink

/-!
# Frames at a translated point and after relabelling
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


variable {k ψ} {b : Pattern I k.V} {x : A.X} {f : I → Name}

namespace Chart

variable (h : k.Chart ψ b x f)

include h

theorem advance {q : D} (ha : k.Advance q x) (hb : k.Advance q⁻¹ (A.T.T q x))
    (hc : k.Coherent ψ b.U x) :
    k.Chart ψ b (A.T.T q x) (fun i => k.advance q x (f i)) := by
  have hd := ha.corresponds hb
  refine ⟨fun i => hd.into _ (h.into i),?_,?_,?_,?_⟩
  · exact fun i j he => h.inj (hd.inj _ _ (h.into i) (h.into j) he)
  · intro c h₁
    obtain ⟨e,he,hh⟩ := hd.onto c h₁
    obtain ⟨i,rfl⟩ := h.onto e he
    exact ⟨i,hh⟩
  · have ht : Carries (state A x) (A.T.T q) (linesOf A f)
        (linesOf A (fun i => k.advance q x (f i))) := by
      intro i
      obtain ⟨z,hz⟩ := (ha.moves _ (h.into i)).2
      exact ⟨z,hz.mono fun _ ht => div_eq_iff_eq_mul.mp ht⟩
    exact (ht.same ha.state_map).kernel_eq.symm.trans h.relation
  have hv : k.values ψ (A.T.T q x) (fun i => k.advance q x (f i)) =
      (fun i => b.U q (k.values ψ x f i)) :=
    funext fun i => hc q _ (h.into i)
  rw [hv]
  exact h.distances.move q

theorem reindex (p : b.symmetries) : k.Chart ψ b x (f ∘ p.val) := by
  refine ⟨fun i => h.into _,h.inj.comp p.val.injective,?_,?_,h.distances.reindex p.property.1⟩
  · intro c hc
    obtain ⟨i,rfl⟩ := h.onto c hc
    exact ⟨p.val⁻¹ i,by simp⟩
  apply SetLike.ext
  intro w
  have he : linesOf A (f ∘ p.val) = linesOf A f ∘ p.val := rfl
  rw [he]
  change Flat (state A x) (word (linesOf A f ∘ p.val) w) ↔ _
  rw [← word_map]
  change FreeAbelianGroup.map p.val w ∈ Relations.kernel (state A x) (linesOf A f) ↔ _
  rw [h.relation]
  exact p.property.2 w

theorem pure (ho : Relations.Pure (state A x) (linesOf A (Subtype.val (p := k.present x)))) :
    Relations.Pure (state A x) (linesOf A f) :=
  ho.reindex (fun i => (⟨f i,h.into i⟩ : k.Labels x))

end Chart

end Kind
end Pythagorean.Codes

