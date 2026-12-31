import Pythagorean.ScalarRow
import Pythagorean.JointImage

/-!
# Choosing the ordinary or square normalization at every minimal prime
-/

noncomputable section

namespace Pythagorean.Commuting

open Labels Set Bohr

variable {K R M ι : Type} [Field K] [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
  {u : ι → Weights} {P : Ultrafilter ι} {E : Set Param}
  {g : D → Rˣ} {w : D →* Kˣ} {I J : Ideal R} {x z t : M}

def Good (u : ι → Weights) (P : Ultrafilter ι) (E : Set Param)
    {H : Type} [CommGroup H] (f : D → H) : Prop :=
  (range f).Finite ∧ ∃ A, Rare u P A ∧ Determines f (E \ A)

theorem Evidence.alternative (h : Evidence g I E x z t) (ht : RotationTest u P)
    (he : ¬ Rare u P E) (hg : FiniteDefect g) (hs : ScalarProblem w u P)
    (hJ : J ∈ I.minimalPrimes) :
    Good u P E (reduced J g) ∨ (SquareLaw w ∧ Good u P E (reduced J (deform g w))) := by
  let _ : J.IsPrime := hJ.1.1
  have hd : FiniteDefect (reduced J g) := hg.map (residue J)
  by_cases hne : ∃ p ∈ E, ∃ q ∈ E, reduced J g (legOne p) ≠ reduced J g (legOne q)
  · obtain ⟨p,hp,q,hq,hn⟩ := hne
    obtain ⟨a,b,c,ha,hb,hc,hr⟩ := Row.reduce h hJ hp hq hn
    rcases hs _ hd a b c ha hb hc E hr he with hf | ⟨hw,hf⟩
    · exact Or.inl ⟨hf,∅,Rare.empty _ _,fun r hr' s hs' =>
        hr.determines ha r hr'.1 s hs'.1⟩
    right
    rw [show reduced J (deform g w) = deform (reduced J g) w from funext (reduce_deform J g w)]
    refine ⟨hw,hf,_,hr.alignment ht hw hf,?_⟩
    intro r hr' s hs' _
    have hr₁ := (not_and.mp hr'.2) hr'.1
    have hs₁ := (not_and.mp hs'.2) hs'.1
    have hr₂ := (not_not.mp hr₁).1
    have hs₂ := (not_not.mp hs₁).1
    exact Units.ext (mul_left_cancel₀ ha (hr₂.trans hs₂.symm))
  · push Not at hne
    obtain ⟨p,hp⟩ : E.Nonempty := by
      by_contra hn
      exact he ((Rare.empty u P).mono fun p hp => (hn ⟨p,hp⟩).elim)
    have hpos : ¬ Rare u P {q | reduced J g (legOne q) = reduced J g (legOne p)} :=
      fun hr => he (hr.mono fun q hq => hne q hq p hp)
    have h₁ : CompactTest u P legOne := ht.first
    exact Or.inl ⟨h₁.finite_defect hd _ hpos,∅,Rare.empty _ _,
      fun q hq r hr _ => hne q hq.1 r hr.1⟩

abbrev Places (I : Ideal R) := ↥I.minimalPrimes

def profile (I : Ideal R) (g : D → Rˣ) (w : D →* Kˣ) (b : Places I → Prop)
    [DecidablePred b] (q : D) (j : Places I) : (R ⧸ j.val)ˣ :=
  if b j then reduced j.val (deform g w) q else reduced j.val g q

theorem Evidence.joint (h : Evidence g I E x z t) (ht : RotationTest u P)
    (he : ¬ Rare u P E) (hg : FiniteDefect g) (hs : ScalarProblem w u P) :
    ∃ (b : Places I → Prop) (_ : DecidablePred b),
      (∀ j, b j → SquareLaw w) ∧ (range (profile I g w b)).Finite := by
  classical
  let b := fun j : Places I => ¬ Good u P E (reduced j.val g)
  have h' (j : Places I) (hj : b j) := (h.alternative ht he hg hs j.property).resolve_left hj
  refine ⟨b,inferInstance,fun j hj => (h' j hj).1,joint_image ?_ ht he ?_⟩
  · obtain ⟨L,hL⟩ := hg
    let d := fun a : Rˣ => fun j : Places I => residue j.val a
    refine ⟨L.image d,fun q r => ?_⟩
    obtain ⟨a,ha,hqr⟩ := hL q r
    refine ⟨_,Finset.mem_image_of_mem d ha,?_⟩
    funext j
    simp only [profile,Pi.mul_apply,reduced,deform,d,hqr,map_mul,map_div]
    split
    · simp only [div_eq_mul_inv,mul_inv_rev]
      ac_rfl
    · rfl
  · intro j
    by_cases hj : b j
    · simpa only [profile,if_pos hj,Good] using (show Good u P E _ from (h' j hj).2)
    · have hh : Good u P E (reduced j.val g) := not_not.mp hj
      simpa only [profile,if_neg hj,Good] using hh

end Pythagorean.Commuting

