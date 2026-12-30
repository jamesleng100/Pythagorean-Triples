import Pythagorean.Enumerate

/-!
# The induced permutation cocycle on an enumeration
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Filter
open Pythagorean.Ordering

variable {Y E G : Type} {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  [b : MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  {μ : Measure Y} [IsProbabilityMeasure μ] {T : Action μ}
  {a : D → Y → Equiv.Perm E} {I : Y → Finset E} {s : ℕ}
  {e : Y → Fin s → E} {τ : D → Y → Equiv.Perm (Fin s)}

theorem measurable_lookup [MeasurableSpace G] {l : Y → E} {f : E → Y → G}
    (hl : Measurable l) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun y => f (l y) y) := by
  have hm : Measurable (fun z : E × Y => f z.1 z.2) :=
    measurable_from_prod_countable_right hf
  exact hm.comp (hl.prodMk measurable_id)

structure Indexed (T : Action μ) (a : D → Y → Equiv.Perm E) (I : Y → Finset E)
    (e : Y → Fin s → E) (τ : D → Y → Equiv.Perm (Fin s))
    (U : MeasurableSpace Y) : Prop where
  labels : Measurable[U,inferInstance] e
  permutations : ∀ q, Measurable[U,inferInstance] (τ q)
  covers : letI : MeasurableSpace Y := m
           ∀ᵐ y ∂μ, Enumerates (I y) (e y)
  moves : letI : MeasurableSpace Y := m
          ∀ q, ∀ᵐ y ∂μ, ∀ j, e (T.T q y) (τ q y j) = a q y (e y j)

theorem Family.index (h : Family T a I U) (hu : U ≤ m) (hi : T.Invariant U)
    (he : Invariant.JointlyErgodic T.T μ) {v : E} (hv : ∀ᵐ y ∂μ, v ∈ I y) :
    ∃ (s : ℕ) (j : Fin s) (e : Y → Fin s → E) (τ : D → Y → Equiv.Perm (Fin s)),
      Indexed T a I e τ U ∧ ∀ y, e y j = v := by
  obtain ⟨s,hs⟩ := h.size hu he
  obtain ⟨y,hy,hy'⟩ := (hs.and hv).exists
  have hpos : 0 < s := hy ▸ Finset.card_pos.mpr ⟨v,hy'⟩
  let j : Fin s := ⟨0,hpos⟩
  let e := enumerate v j ∘ I
  let d (q) (y) : Fin s → E := a q y ∘ e y
  let τ := fun q y => matchPerm (d q y) (e (T.T q y))
  have hm : Measurable[U,inferInstance] e :=
    (measurable_of_countable (enumerate v j)).comp h.measurable
  have hg : ∀ᵐ y ∂μ, Enumerates (I y) (e y) := by
    filter_upwards [hs,hv] with y hy hy'
    exact enumerates j hy' hy
  refine ⟨s,j,e,τ,⟨hm,?_,hg,?_⟩,fun _ => enumerate_at _ _ _⟩
  · intro q
    have hq := h.transport.measurable q
    let hT := T.T q
    let _ : MeasurableSpace Y := U
    have hd : Measurable (d q) := by
      apply measurable_pi_lambda
      intro i
      exact measurable_lookup (f := fun z y => a q y z)
        ((measurable_pi_apply i).comp hm) hq
    have ht : Measurable hT := fun _ ha => hi q _ ha
    exact measurable_matchPerm hd (hm.comp ht)
  · intro q
    filter_upwards [hg,(T.preserves q).quasiMeasurePreserving.ae hg,h.move hu q]
      with y hy hq hq' i
    refine matchPerm_spec ((a q y).injective.comp hy.1) (fun k => ?_) i
    exact (hq.2 _).mp (hq' _ ((hy.2 _).mpr ⟨k,rfl⟩))

omit [Countable E] [MeasurableSingletonClass E] [IsProbabilityMeasure μ] in
theorem Indexed.one (h : Indexed T a I e τ U) (ht : Transport T a U) :
    ∀ᵐ y ∂μ, τ 1 y = 1 := by
  filter_upwards [h.covers,h.moves 1,ht.identity] with y hy he ha
  apply Equiv.ext
  intro j
  apply hy.1
  simpa only [T.one,ha,Equiv.Perm.one_apply] using he j

omit [Countable E] [MeasurableSingletonClass E] [IsProbabilityMeasure μ] in
theorem Indexed.mul (h : Indexed T a I e τ U) (ht : Transport T a U) (q r : D) :
    ∀ᵐ y ∂μ, τ (q*r) y = τ q (T.T r y) * τ r y := by
  filter_upwards [h.moves (q*r),h.moves r,(T.preserves r).quasiMeasurePreserving.ae (h.moves q),
    ht.compose q r,(T.preserves (q*r)).quasiMeasurePreserving.ae h.covers]
    with y hqr hr hq ha hy
  apply Equiv.ext
  intro j
  apply hy.1
  rw [hqr,ha,Equiv.Perm.mul_apply,T.mul,hq,hr]

end Pythagorean.Labels
