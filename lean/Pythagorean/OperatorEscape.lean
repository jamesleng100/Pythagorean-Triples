import Pythagorean.OperatorInput

/-!
# Exact equations for a possibly noncommuting operator family

In the two-term case use the defect identity in the order
(legTwo, legRatio). This puts the finite list of errors on the input
side and uses no commutation of the operators.
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {l : D → H} {F : D → AddAut A}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

structure OperatorEscape (F : D → AddAut A) (u : ι → Weights) (P : Ultrafilter ι) : Prop where
  defect : FiniteDefect F
  first : Avoids F u P legOne
  second : Avoids F u P legTwo
  ratio : Avoids F u P legRatio

theorem CommutingOperators.escape (h : CommutingOperators F u P) : OperatorEscape F u P :=
  ⟨h.defect,h.first,h.second,h.ratio⟩

theorem CentralSystem.escape (h : CentralSystem σ R l u P) :
    OperatorEscape (fun q => R (l q)) u P := by
  have he : Adjusts l l := ⟨{1},fun q => ⟨1,by simp,by rw [mul_one]⟩⟩
  exact ⟨h.kernel.defect h.defect,h.first.avoid he,h.second.avoid he,h.ratio.avoid he⟩

theorem OperatorEscape.two (h : OperatorEscape F u P) (hx : x ≠ 0) (z : A) :
    Rare u P (operatorEvent F x z 0) := by
  obtain ⟨B,hB⟩ := h.defect
  let E := fun e : AddAut A => {p | F (legRatio p) (e x) = -z}
  have hr (e : AddAut A) : Rare u P (E e) :=
    h.ratio _ (fun he => hx (e.injective (he.trans (map_zero _).symm))) _
  apply (Rare.finiteUnion (s := B) (E := E) fun e _ => hr e).mono
  intro p hp
  have hq : legTwo p * legRatio p = legOne p := by
    rw [mul_comm,show legRatio p = legOne p / legTwo p from (legOne_div_legTwo p).symm,
      div_mul_cancel]
  obtain ⟨e,he,hh⟩ := hB (legTwo p) (legRatio p)
  rw [hq] at hh
  change F (legOne p) x + F (legTwo p) z + 0 = 0 at hp
  rw [hh,add_zero] at hp
  refine mem_iUnion₂.mpr ⟨e,he,?_⟩
  apply (F (legTwo p)).injective
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left hp

def Active (F : D → AddAut A) (u : ι → Weights) (P : Ultrafilter ι) (x z t : A) : Prop :=
  ¬ Rare u P (operatorEvent F x z t)

theorem Active.dichotomy (hs : Active F u P x z t) (h : OperatorEscape F u P) :
    (x = 0 ∧ z = 0 ∧ t = 0) ∨ (x ≠ 0 ∧ z ≠ 0 ∧ t ≠ 0) := by
  by_cases hx : x = 0
  · left
    subst x
    have hz : z = 0 := by
      by_contra hn
      apply hs
      apply (h.second z hn (-t)).mono
      intro p hp
      change F (legOne p) 0 + F (legTwo p) z + t = 0 at hp
      rw [map_zero,zero_add] at hp
      exact eq_neg_of_add_eq_zero_left hp
    subst z
    refine ⟨rfl,rfl,?_⟩
    by_contra ht
    apply hs
    apply (Rare.empty u P).mono
    intro p hp
    simp [operatorEvent,ht] at hp
  · right
    refine ⟨hx,?_,fun ht => hs (ht.symm ▸ h.two hx z)⟩
    rintro rfl
    apply hs
    apply (h.first x hx (-t)).mono
    intro p hp
    change F (legOne p) x + F (legTwo p) 0 + t = 0 at hp
    rw [map_zero,add_zero] at hp
    exact eq_neg_of_add_eq_zero_left hp

theorem Active.map (hs : Active F u P x z t) (f : A →+ A)
    (hf : ∀ q a, f (F q a) = F q (f a)) : Active F u P (f x) (f z) (f t) := by
  intro hr
  apply hs
  apply hr.mono
  intro p hp
  change F (legOne p) (f x) + F (legTwo p) (f z) + f t = 0
  rw [← hf,← hf,← map_add,← map_add,show F (legOne p) x + F (legTwo p) z + t = 0 from hp,
    map_zero]

theorem Active.scale (hs : Active F u P x z t) (n : ℕ) :
    Active F u P (n • x) (n • z) (n • t) :=
  hs.map (n • AddMonoidHom.id A) fun q v => (map_nsmul (F q) n v).symm

end Pythagorean.Labels
