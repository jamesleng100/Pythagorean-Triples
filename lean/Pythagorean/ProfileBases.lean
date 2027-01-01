import Pythagorean.ProfileExperiment
import Pythagorean.PrincipalSignals

/-!
# Bounded lists in the presence of one unbounded cyclic shift
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Principal Residues Pythagorean.Cube Finset Equiv
open scoped Classical

variable {G : Type} [CommGroup G] {N Q M ℓ b : ℕ} {L : Eight → Lattice}
    {δ ρ η : ℝ} {U : D →* G}

def listBound (M : ℕ) := max M (M ^ Fintype.card Eight)

def periodic (v : ZMod M → G) (g : G) (e : ZMod Q → ℕ) (x : ZMod Q) :=
  v x.val * g ^ e x

theorem period_few [NeZero M] (U : D →* G) (v : ZMod M → G) (g : G)
    (e : ZMod Q → ℕ) (N : ℕ) (he : 0 < η) :
    FewModulo (fun n : Interval N => U (posNat n.val))
      (fun n => quotient U (periodic v g e) n.val) g (listBound M) (η/2) := by
  let s := univ.image v
  refine ⟨s,(card_image_le.trans_eq (by rw [card_univ,ZMod.card])).trans
    (le_max_left _ _),?_⟩
  have ht (n : Interval N) : ∃ y ∈ s, ∃ k : ℕ,
      U (posNat n.val) / quotient U (periodic v g e) n.val = y*g^k := by
    let x := (n.val:ZMod Q)
    exact ⟨v x.val,mem_image_of_mem _ (mem_univ _),e x,div_div_cancel _ _⟩
  refine ((empirical (@id (Interval N))).mono (B := ∅)
    (fun n hn => (hn (ht n)).elim)).trans ?_
  rw [Mass.empty]
  exact (half_pos he).le

variable [NeZero Q]

def lineTimes (L : Eight → Lattice) (e : ZMod Q → ℕ) (r : Fin (Residues.count Q))
    (i : Eight) := e (project Q (L i) (index Q r))

theorem period_cover [NeZero M] (L : Eight → Lattice) (v : ZMod M → G) (g : G)
    (e : ZMod Q → ℕ) :
    ∃ s : Finset (Eight → G), s.card ≤ listBound M ∧
      ∀ r, ∃ z ∈ s, shifts L (periodic v g e) (index Q r) = augment g (lineTimes L e r) z := by
  let h := fun x : Eight → ZMod M => v ∘ x
  refine ⟨univ.image h,card_image_le.trans ?_,fun r => ?_⟩
  · rw [card_univ,Fintype.card_fun,ZMod.card]
    exact le_max_right _ _
  let x := fun i : Eight => ((project Q (L i) (index Q r)).val : ZMod M)
  exact ⟨h x,mem_image_of_mem _ (mem_univ _),funext fun i => mul_comm _ _⟩

def Spread (L : Eight → Lattice) (e : ZMod Q → ℕ) (ℓ b M : ℕ) (δ : ℝ) :=
  ∃ (good : Set (Fin (Residues.count Q))) (ε : ℝ),
    empirical (@id (Fin (Residues.count Q))) goodᶜ ≤ δ/16 ∧ 0 ≤ ε ∧
    Fintype.card (Perm Four) * ε < (δ/16)/((listBound M:ℝ)+1) ∧
    Dispersed (empirical (@id (Fin (Residues.count Q)))) good
      (fun r i => (pairedTime (lineTimes L e r) i : ZMod (ℓ^b))) ε

theorem period_signals [NeZero M] (hl : ℓ.Prime) (he : 0 < η)
    (v : ZMod M → G) (g : G) (e : ZMod Q → ℕ)
    (X : Experiment L N (Residues.count Q) δ ρ U)
    (hr : X.residual = (fun n => quotient U (periodic v g e) n.val))
    (hs : X.shift = fun i => shifts L (periodic v g e) (index Q i))
    (hd : Spread L e ℓ b M δ) : Signals X ℓ b (listBound M) η := by
  obtain ⟨good,ε,hbad,hε,hsmall,hspread⟩ := hd
  obtain ⟨s,hsize,hcover⟩ := period_cover L v g e
  refine Or.inr ⟨hl,⟨⟨g,lineTimes L e,?_,good,hbad,s,hsize,?_,ε,hε,hsmall,hspread⟩⟩⟩
  · rw [hr]
    exact period_few U v g e N he
  rw [hs]
  exact fun r _ => hcover r

end Pythagorean.Profiles

