import Pythagorean.AxisGrid

/-!
# Independent product grids give all the rank assumptions on the array
-/

noncomputable section

namespace Pythagorean.Faces

open Set Function

variable {I J E : Type} [DecidableEq I] [Field E] {F : Subfield E}

omit [Field E] in
theorem nine_includes (W : Axis → Axis → Set E) (a b c u t w : Axis) (r s : Fin 3) :
    W (![a,b,c] r) (![u,t,w] s) ⊆ nine W a b c u t w := by
  have he (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  intro x hx
  rcases he r with rfl|rfl|rfl <;> rcases he s with rfl|rfl|rfl <;>
    simp only [nine,mem_union] <;> first
    | exact .inr hx
    | exact .inl (.inr hx)
    | exact .inl (.inl (.inr hx))
    | exact .inl (.inl (.inl (.inr hx)))
    | exact .inl (.inl (.inl (.inl (.inr hx))))
    | exact .inl (.inl (.inl (.inl (.inl (.inr hx)))))
    | exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hx))))))
    | exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hx)))))))
    | exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl hx)))))))

namespace GridFree

variable [Fintype J] {W : Position I → J → E} (h : GridFree F W)
  {i j : I} {v : Position I}

include h

theorem nine_rank (hij : i ≠ j) (hv : Live v) {a b c u t w : Axis}
    (ha : Lin3 a b c) (hu : Lin3 u t w) :
    ↑(9 * Fintype.card J) ≤ (geom F).eRk (nine (plane (block W) v i j) a b c u t w) := by
  obtain ⟨q,hq,hq'⟩ := complete_position hv
  have hz : atGrid q 0 = v := funext hq'
  let g := fun z : Fin 3 × Fin 3 => update (update (0 : I → Fin 3) i z.1) j z.2
  have hg : Injective g := by
    intro x y he
    apply Prod.ext
    · simpa only [g,update_of_ne hij,update_self] using congrFun he i
    simpa only [g,update_self] using congrFun he j
  have ht := (hq.update i ![a,b,c] ha).update j ![u,t,w] hu
  have hh := h.minor_rank ht hg (S := nine (plane (block W) v i j) a b c u t w) (by
    intro z
    unfold g
    rw [atGrid_update,atGrid_update,hz]
    exact nine_includes (plane (block W) v i j) a b c u t w z.1 z.2)
  rw [Fintype.card_prod,Fintype.card_fin] at hh
  exact hh

theorem arrangement (hadd : ∀ v i a b, slice (block W) v i (a+b) ⊆
    acl F (slice (block W) v i a ∪ slice (block W) v i b)) :
    Arrangement F (Fintype.card J) (block W) where
  zero := block_zero W
  axis := fun v i hv => h.line hv (hadd v i)
  nine_rank := by
    intro i j hij v hv a b c u t w ha hu
    exact h.nine_rank hij hv ha hu

end GridFree

end Pythagorean.Faces

