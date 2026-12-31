import Pythagorean.LocalAtom
import Pythagorean.DefectAtoms

/-!
# Coincidences in a non-Archimedean valuation
-/

noncomputable section

namespace Pythagorean.Local

open Labels Set Filter Successive Sieve

variable {G H : Type} [CommGroup G] [CommGroup H] {g j : D → G} {P : Ultrafilter Five}

omit [CommGroup G] in
theorem FiniteNear.of_range (h : (range g).Finite) : FiniteNear g :=
  ⟨_,h,Eventually.of_forall fun q => ⟨q,rfl⟩⟩

theorem FiniteNear.map (h : FiniteNear g) (φ : G →* H) : FiniteNear (φ ∘ g) := by
  obtain ⟨B,hB,hb⟩ := h
  exact ⟨_,hB.image φ,hb.mono fun q hq => ⟨g q,hq,rfl⟩⟩

theorem FiniteNear.div (h : FiniteNear g) (h' : FiniteNear j) :
    FiniteNear (fun q => g q / j q) := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨C,hC,hc⟩ := h'
  refine ⟨_,hB.image2 (· / ·) hC,?_⟩
  filter_upwards [hb,hc] with q hq hr
  exact ⟨_,hq,_,hr,rfl⟩

theorem equal_first_ratio (ht : RotationTest weights P) (hf : FiniteDefect g)
    (a b : G) (he : ¬ Rare weights P {p | a * g (legOne p) = b * g (legTwo p)}) :
    (range g).Finite := by
  classical
  obtain ⟨B,hB⟩ := hf
  let F := fun d => b / (a*d)
  have hr : CompactTest weights P legRatio := ht.ratio
  refine hr.finite_atom ⟨B,hB⟩ (B.image F) (fun h => he (h.mono ?_))
  intro p hp
  obtain ⟨d,hd,hh⟩ := hB (legRatio p) (legTwo p)
  have ht' : legRatio p * legTwo p = legOne p := by
    rw [legRatio,← legOne_div_legTwo,div_mul_cancel]
  rw [ht'] at hh
  change a * g (legOne p) = b * g (legTwo p) at hp
  rw [hh] at hp
  apply Finset.mem_image.mpr
  refine ⟨d,hd,?_⟩
  unfold F
  have hc : b = g (legRatio p)*(a*d) :=
    mul_right_cancel (show b*g (legTwo p) = g (legRatio p)*(a*d)*g (legTwo p) by
      rw [← hp]; ac_rfl)
  rw [hc,mul_div_cancel_right]

theorem three_collisions {E : Set Param} (ht : RotationTest weights P)
    (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (hf : FiniteDefect g) (he : ¬ Rare weights P E) (a b c : G)
    (h : ∀ p ∈ E, a * g (legOne p) = b * g (legTwo p) ∨
      a * g (legOne p) = c ∨ b * g (legTwo p) = c) : FiniteNear g := by
  by_contra hn
  have h₁ : Rare weights P {p | a * g (legOne p) = b * g (legTwo p)} :=
    Classical.byContradiction fun hr => hn (.of_range (equal_first_ratio ht hf a b hr))
  have ht' : CompactTest weights P legOne := ht.first
  have h₂ : Rare weights P {p | g (legOne p) = c/a} :=
    Classical.byContradiction fun hr => hn (.of_range (ht'.finite_defect hf (c/a) hr))
  have h₃ : Rare weights P {p | g (legTwo p) = c/b} :=
    Classical.byContradiction fun hr => hn (atom_near hp ha hf hr)
  apply he
  refine (h₁.union (h₂.union h₃)).mono ?_
  intro p h'
  rcases h p h' with hh|hh|hh
  · exact Or.inl hh
  · right; left; rw [mem_ofPred_eq,← hh,mul_comm,mul_div_cancel_right]
  · right; right; rw [mem_ofPred_eq,← hh,mul_comm,mul_div_cancel_right]

end Pythagorean.Local

