import Pythagorean.ActionModule
import Pythagorean.FieldProblem
import Pythagorean.DefectRange

/-!
# A commutative group algebra for the operator family
-/

noncomputable section

namespace Pythagorean.Commuting

open Labels Set

variable {A K R M ι : Type} [AddCommGroup A] [Field K] [Module K A]
  [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
  {u : ι → Weights} {P : Ultrafilter ι} {F : D → AddAut A} {g : D → Rˣ}

structure Realization (K : Type) [Field K] [Module K A] [Algebra K R] (F : D → AddAut A)
    (g : D → Rˣ) (e : A ≃+ M) : Prop where
  lift : ∀ q v, e (F q v) = (g q : R) • e v
  linear : ∀ (c : K) v, e (c • v) = algebraMap K R c • e v

open scoped IsMulCommutative in
theorem realize (h : CommutingOperators F u P)
    (hK : ∀ a : AddAut A, ∀ (c : K) v, a (c • v) = c • a v) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R)
      (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (g : D → Rˣ) (e : A ≃+ M), FiniteDefect g ∧ Realization K F g e := by
  let H := Subgroup.closure (range F)
  have : IsMulCommutative H := Subgroup.isMulCommutative_closure (by
    rintro _ ⟨q,rfl⟩ _ ⟨d,rfl⟩
    exact (h.commute q d).eq)
  let _ : CommGroup H := inferInstance
  let l := fun q => (⟨F q,Subgroup.subset_closure ⟨q,rfl⟩⟩ : H)
  have hl : FiniteDefect l := h.defect.transfer fun _ _ he => Subtype.ext he
  let φ := (MonoidAlgebra.of K H).toHomUnits
  have hh : LinearOver K H.subtype := fun a => hK a.val
  refine ⟨MonoidAlgebra K H,inferInstance,inferInstance,hh.rep.asModule,inferInstance,
    inferInstance,fun q => φ (l q),hh.lift.toAddEquiv,hl.map φ,?_,?_⟩
  · exact fun q v => hh.lift_apply (l q) v
  · intro c v
    change hh.lift (c • v) = algebraMap K (MonoidAlgebra K H) c • hh.lift v
    rw [map_smul,algebraMap_smul]

variable {e : A ≃+ M} {x z t : A}

def pull (e : A ≃+ M) (r : R) : A →+ A where
  toFun v := e.symm (r • e v)
  map_zero' := by simp
  map_add' v w := by simp [smul_add]

theorem Realization.intertwines (h : Realization K F g e) (r : R) :
    Intertwines F (pull e r) := by
  intro q v
  apply e.injective
  change e (e.symm (r • e (F q v))) = _
  rw [e.apply_symm_apply,h.lift,h.lift]
  change r • (g q:R) • e v = (g q:R) • e (e.symm (r • e v))
  rw [e.apply_symm_apply,smul_comm]

theorem Realization.equivalent (h : Realization K F g e) (hf : CommutingOperators F u P)
    (hs : Active F u P x z t) (r : R) :
    (r • e x = 0 ↔ r • e z = 0) ∧ (r • e x = 0 ↔ r • e t = 0) := by
  have hh (a : A) : pull e r a = 0 ↔ r • e a = 0 := by
    change e.symm (r • e a) = 0 ↔ _
    exact e.symm.map_eq_zero_iff
  simp only [← hh]
  have hk := hs.faithful hf.escape (h.intertwines r)
  exact ⟨⟨fun a => (hk (.inl a)).2.1,fun a => (hk (.inr (.inl a))).1⟩,
    ⟨fun a => (hk (.inl a)).2.2,fun a => (hk (.inr (.inr a))).1⟩⟩

end Pythagorean.Commuting

