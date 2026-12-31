import Pythagorean.ManyReturns
import Pythagorean.ReturnWindow

/-!
# Uniformly bounding finite projections by the conditional translation test

Choose the projections after the list of translations. If the second
value determines the first on the event, only the two entries of the
error lists are available to distinguish overlapping translations.
-/

noncomputable section

namespace Pythagorean.Bohr

open Labels Filter Set

variable {ι G H : Type} [CommGroup G] [CommGroup H] {u : ι → Weights} {P : Ultrafilter ι}
  {E : Set Param} {f : D → G} {ε : ℝ} {B : Finset G} {n : ℕ}

def Determines (f : D → H) (E : Set Param) : Prop :=
  ∀ p ∈ E, ∀ r ∈ E, f (legTwo p) = f (legTwo r) → f (legOne p) = f (legOne r)

theorem Window.bound (hw : Window f B) (ht : RotationTest u P) (he : Rich u P E ε)
    (hn : (↑(B.card * B.card + 1):ℝ) < n * ε) (q : Fin n → D)
    (π : G →* H) (hp : (range fun t => π (f t)).Finite)
    (hd : Determines (fun t => π (f t)) E) :
    ¬ Function.Injective (fun i => π (f (q i))) := by
  intro hi
  obtain ⟨j,p,a,ha⟩ := many_returns ht he hn q
  let k := B.card * B.card + 1
  have hs (l : Fin k) : ∃ b ∈ B, ∀ᶠ i in (tests : Filter TestIndex),
      π (f (legOne (a i l))) = π (f (q (j l))) * π (f (legOne (p i))) * π b :=
    hw π hp tests (q (j l)) (fun i => legOne (a i l)) (fun i => legOne (p i)) (ha l).2.1
  have h₂ (l : Fin k) : ∃ b ∈ B, ∀ᶠ i in (tests : Filter TestIndex),
      π (f (legTwo (a i l))) = π (f 1) * π (f (legTwo (p i))) * π b :=
    hw π hp tests 1 (fun i => legTwo (a i l)) (fun i => legTwo (p i)) (by simp only [one_mul]; exact (ha l).2.2)
  choose b hb h₁ using hs
  choose c hc h₂ using h₂
  let code (l : Fin k) : ↥B × ↥B := (⟨b l,hb l⟩,⟨c l,hc l⟩)
  have hinj : Function.Injective code := by
    intro x y hxy
    have eb : b x = b y := congrArg (fun t : ↥B × ↥B => t.1.val) hxy
    have ec : c x = c y := congrArg (fun t : ↥B × ↥B => t.2.val) hxy
    obtain ⟨i,ix,iy,jx,jy⟩ := ((h₁ x).and ((h₁ y).and ((h₂ x).and (h₂ y)))).exists
    have e := hd _ ((ha x).1 i) _ ((ha y).1 i) (by dsimp only; rw [jx,jy,ec])
    dsimp only at e
    rw [ix,iy,eb] at e
    exact j.injective (hi (mul_right_cancel (mul_right_cancel e)))
  have h := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at h
  exact (Nat.not_succ_le_self _) h

theorem finite_of_projections (hf : FiniteDefect f) (ht : RotationTest u P)
    (he : ¬ Rare u P E)
    (h : ∀ (n : ℕ) (q : Fin n → D), Function.Injective (f ∘ q) →
      ∃ (H : Type) (_ : CommGroup H) (π : G →* H) (A : Set Param),
        (range fun t => π (f t)).Finite ∧ Function.Injective (fun i => π (f (q i))) ∧
        Rare u P A ∧ Determines (fun t => π (f t)) (E \ A)) :
    (range f).Finite := by
  obtain ⟨B,hw⟩ := return_window hf
  obtain ⟨ε,hε,hr⟩ := Recovery.not_rare_lower he
  obtain ⟨n,hn⟩ := exists_nat_gt ((↑(B.card * B.card + 1):ℝ) / (ε/2))
  by_contra hi
  have : Infinite (range f) := Set.Infinite.to_subtype hi
  let a := Infinite.natEmbedding (range f)
  choose q hq using fun i : Fin n => (a i.val).property
  have hi' : Function.Injective (f ∘ q) := by
    intro i j e
    exact Fin.ext (a.injective (Subtype.ext ((hq i).symm.trans (e.trans (hq j)))))
  obtain ⟨H,_,π,A,hp,hinj,ha,hd⟩ := h n q hi'
  exact hw.bound ht (Rich.remove hr hε ha) ((div_lt_iff₀ (half_pos hε)).mp hn)
    q π hp hd hinj

end Pythagorean.Bohr

