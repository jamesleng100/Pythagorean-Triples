import Pythagorean.CollisionEnergy

/-!
# Choosing many characters with uniformly distributed differences
-/

noncomputable section

namespace Pythagorean.Recovery

open Set Filter
open scoped Topology

variable {G H ι : Type} [CommGroup G] [CommGroup H] {u : ι → Weights} {P : Ultrafilter ι}

theorem choose_differences (η : D →* G) (hη : Function.Surjective η)
    (hu : Uncountable (G →* H)) {B : Set (D →* H)} (hb : B.Countable) (n : ℕ) :
    ∃ χ : Fin n → G →* H, ∀ i j, i ≠ j → (χ i / χ j).comp η ∉ B := by
  classical
  let f := fun χ : G →* H => χ.comp η
  have hi : Function.Injective f := by
    intro χ ψ he
    apply MonoidHom.ext
    intro x
    obtain ⟨q,rfl⟩ := hη x
    exact DFunLike.congr_fun he q
  induction n with
  | zero => exact ⟨fun _ => 1,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨χ,hχ⟩ := ih
    let bad := fun i => ((fun b => b*f (χ i)) '' B) ∪ ((fun b => f (χ i)/b) '' B)
    have hf : (⋃ i, bad i).Countable := countable_iUnion fun _ =>
      (hb.image _).union (hb.image _)
    obtain ⟨ψ,hψ⟩ : ∃ ψ, f ψ ∉ ⋃ i, bad i := by
      by_contra! hn
      have h₀ : (univ : Set (G →* H)).Countable :=
        (hf.preimage hi).mono fun x _ => hn x
      exact not_countable (countable_univ_iff.mp h₀)
    refine ⟨Fin.cons ψ χ,?_⟩
    intro i j hn
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hn rfl).elim
      | succ j =>
        intro he
        simp only [Fin.cons_succ,Fin.cons_zero] at he
        apply hψ
        exact mem_iUnion.mpr ⟨j,Or.inl ⟨f ψ / f (χ j),he,div_mul_cancel _ _⟩⟩
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        intro he
        simp only [Fin.cons_succ,Fin.cons_zero] at he
        apply hψ
        exact mem_iUnion.mpr ⟨i,Or.inr ⟨f (χ i) / f ψ,he,div_div_cancel _ _⟩⟩
      | succ j =>
        simp only [Fin.cons_succ]
        exact hχ i j (fun h => hn (congrArg Fin.succ h))

variable [Fintype H]

theorem difference_test (η : D →* G) (a : G) (χ ψ : G →* H)
    (h : UniformValue u P ((χ / ψ).comp η)) :
    Tendsto (fun i => (u i).mean fun p =>
      sameValue (χ (η (legTwo p) / a)) (ψ (η (legTwo p) / a))) P
      (𝓝 (1/(Fintype.card H : ℝ))) := by
  classical
  apply (h (χ a / ψ a)).congr'
  filter_upwards with i
  apply Weights.mean_congr
  intro p _
  have he : χ (η (legTwo p)/a) = ψ (η (legTwo p)/a) ↔
      ((χ/ψ).comp η) (legTwo p) = χ a / ψ a := by
    change _ ↔ χ (η (legTwo p)) / ψ (η (legTwo p)) = χ a / ψ a
    rw [map_div,map_div,div_eq_div_iff_mul_eq_mul,div_eq_div_iff_mul_eq_mul,
      mul_comm (ψ (η (legTwo p)))]
  simp only [sameValue,Set.indicator,mem_ofPred_eq,he]

end Pythagorean.Recovery
