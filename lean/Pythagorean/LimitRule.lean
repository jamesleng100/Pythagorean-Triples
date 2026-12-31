import Pythagorean.ReturnRatio

/-!
# A closed form of the deterministic implication at the two ratios

We only test pairs whose second values agree in all limiting
characters and whose first quotient has a limit in the group.
-/

noncomputable section

namespace Pythagorean.Bohr

open Labels Filter Set

variable {ι G : Type} [CommGroup G] {u : ι → Weights} {P : Ultrafilter ι}
  {E : Set Param} {f : D → G}

def LimitRule (f : D → G) (E : Set Param) :=
  ∀ (x y : TestIndex → Param), (∀ i, x i ∈ E) → (∀ i, y i ∈ E) → ∀ b,
    Matches tests (fun i => f (legOne (x i)) / f (legOne (y i))) b →
    Matches tests (fun i => f (legTwo (x i)) / f (legTwo (y i))) 1 → b = 1

theorem finite_limit_rule (hf : FiniteDefect f) (ht : RotationTest u P)
    (he : ¬ Rare u P E) (hd : LimitRule f E) : (range f).Finite := by
  obtain ⟨B,hw⟩ := ratio_window hf
  obtain ⟨ε,hε,hr⟩ := Recovery.not_rare_lower he
  let k := B.card * B.card + 1
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ) / ε)
  by_contra hi
  have : Infinite (range f) := Set.Infinite.to_subtype hi
  let e := Infinite.natEmbedding (range f)
  choose q hq using fun i : Fin n => (e i.val).property
  have hi' : Function.Injective (f ∘ q) := by
    intro i j h
    exact Fin.ext (e.injective (Subtype.ext ((hq i).symm.trans (h.trans (hq j)))))
  obtain ⟨j,p,a,ha⟩ := many_returns ht (show Rich u P E ε from hr) ((div_lt_iff₀ hε).mp hn) q
  have hs (l : Fin k) : ∃ b ∈ B, Matches tests
      (fun i => f (legOne (a i l)) / f (legOne (p i))) (f (q (j l)) * b) :=
    hw tests (q (j l)) _ _ (ha l).2.1
  have ht' (l : Fin k) : ∃ b ∈ B, Matches tests
      (fun i => f (legTwo (a i l)) / f (legTwo (p i))) (f 1 * b) :=
    hw tests 1 (fun i => legTwo (a i l)) (fun i => legTwo (p i))
      (by simp only [one_mul]; exact (ha l).2.2)
  choose b hb h₁ using hs
  choose c hc h₂ using ht'
  let code (l : Fin k) : ↥B × ↥B := (⟨b l,hb l⟩,⟨c l,hc l⟩)
  have hinj : Function.Injective code := by
    intro x y hxy
    have eb : b x = b y := congrArg (fun t : ↥B × ↥B => t.1.val) hxy
    have ec : c x = c y := congrArg (fun t : ↥B × ↥B => t.2.val) hxy
    have hv := (h₁ x).div (h₁ y)
    have hw' := (h₂ x).div (h₂ y)
    simp only [div_div_div_cancel_right,ec,div_self'] at hv hw'
    have h := hd (fun i => a i x) (fun i => a i y) (ha x).1 (ha y).1 _ hv hw'
    apply j.injective
    apply hi'
    have hh := div_eq_one.mp h
    rw [eb] at hh
    exact mul_right_cancel hh
  have h := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at h
  exact (Nat.not_succ_le_self _) h

end Pythagorean.Bohr

