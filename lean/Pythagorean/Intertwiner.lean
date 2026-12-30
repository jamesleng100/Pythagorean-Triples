import Pythagorean.OperatorEscape

/-!
# The cyclic subgroup defined using the centralizer

For commuting operators the image of the full centralizer at one
vector is invariant under the operators. This avoids enumerating
polynomials or choosing words in generators.
-/

noncomputable section

namespace Pythagorean.Labels

variable {A ι : Type} [AddCommGroup A] {F : D → AddAut A}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A} {f g : A →+ A}

def Intertwines (F : D → AddAut A) (f : A →+ A) : Prop :=
  ∀ q v, f (F q v) = F q (f v)

theorem Intertwines.comp (hf : Intertwines F f) (hg : Intertwines F g) :
    Intertwines F (f.comp g) := by
  intro q v
  simp only [AddMonoidHom.comp_apply,hg q,hf q]

theorem Intertwines.add (hf : Intertwines F f) (hg : Intertwines F g) :
    Intertwines F (f+g) := by
  intro q v
  simp only [AddMonoidHom.add_apply,hf q,hg q,map_add]

theorem Intertwines.neg (hf : Intertwines F f) : Intertwines F (-f) := by
  intro q v
  simp only [AddMonoidHom.neg_apply,hf q,map_neg]

theorem Intertwines.sub (hf : Intertwines F f) (hg : Intertwines F g) :
    Intertwines F (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem CommutingOperators.intertwines (h : CommutingOperators F u P) (q : D) :
    Intertwines F (F q).toAddMonoidHom := by
  intro r v
  change (F q * F r) v = (F r * F q) v
  rw [(h.commute q r).eq]

theorem CommutingOperators.intertwines_inverse (h : CommutingOperators F u P) (q : D) :
    Intertwines F (F q).symm.toAddMonoidHom := by
  intro r v
  change (F q).symm (F r v) = F r ((F q).symm v)
  rw [AddEquiv.symm_apply_eq]
  change F r v = (F q * F r) ((F q).symm v)
  rw [(h.commute q r).eq]
  change F r v = F r (F q ((F q).symm v))
  rw [AddEquiv.apply_symm_apply]

def operatorCyclic (F : D → AddAut A) (x : A) : AddSubgroup A where
  carrier := {v | ∃ f : A →+ A, Intertwines F f ∧ f x = v}
  zero_mem' := ⟨0,fun q v => (map_zero (F q)).symm,rfl⟩
  add_mem' := by
    rintro a b ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,rfl⟩
  neg_mem' := by
    rintro a ⟨f,hf,rfl⟩
    exact ⟨-f,hf.neg,rfl⟩

theorem operatorCyclic.self (F : D → AddAut A) (x : A) : x ∈ operatorCyclic F x :=
  ⟨AddMonoidHom.id A,fun _ _ => rfl,rfl⟩

theorem Intertwines.maps (hf : Intertwines F f) {v : A} (hv : v ∈ operatorCyclic F x) :
    f v ∈ operatorCyclic F x := by
  obtain ⟨g,hg,rfl⟩ := hv
  exact ⟨_,hf.comp hg,rfl⟩

theorem Active.faithful (hs : Active F u P x z t) (he : OperatorEscape F u P)
    (hf : Intertwines F f) (h : f x = 0 ∨ f z = 0 ∨ f t = 0) :
    f x = 0 ∧ f z = 0 ∧ f t = 0 := by
  rcases (hs.map f hf).dichotomy he with hh | hh
  · exact hh
  · tauto

end Pythagorean.Labels
