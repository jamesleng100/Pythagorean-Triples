import Pythagorean.DefectRange
import Pythagorean.OperatorInput

/-!
# Restriction of a commuting family with finite defect
-/

noncomputable section

namespace Pythagorean.Labels

variable {A ι : Type} [AddCommGroup A] {F : D → AddAut A}
  {u : ι → Weights} {P : Ultrafilter ι} {M : AddSubgroup A} {r : Param → D}

structure Restricts (F : D → AddAut A) (M : AddSubgroup A) : Prop where
  forward : ∀ q, ∀ v ∈ M, F q v ∈ M
  inverse : ∀ q, ∀ v ∈ M, (F q).symm v ∈ M

namespace Restricts

variable (h : Restricts F M)

def op (q : D) : AddAut M where
  toFun v := ⟨F q v.val,h.forward _ _ v.2⟩
  invFun v := ⟨(F q).symm v.val,h.inverse _ _ v.2⟩
  left_inv _ := Subtype.ext (AddEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (AddEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add (F q) _ _)

theorem error (p : D × D) (v : M) :
    (errorValue h.op p v).val = errorValue F p v.val := rfl

theorem defect (hd : FiniteDefect F) : FiniteDefect h.op := by
  apply hd.transfer
  intro p j he
  apply AddEquiv.ext
  intro v
  apply Subtype.ext
  rw [h.error,h.error,he]

theorem avoid (he : Avoids F u P r) : Avoids h.op u P r := by
  intro x hx z
  have hn : x.val ≠ 0 := fun hh => hx (Subtype.ext hh)
  exact (he _ hn z.val).mono fun _ hp => congrArg Subtype.val hp

theorem commuting (hc : CommutingOperators F u P) : CommutingOperators h.op u P := by
  refine ⟨?_,h.defect hc.defect,h.avoid hc.first,h.avoid hc.second,h.avoid hc.ratio⟩
  intro q b
  apply AddEquiv.ext
  intro v
  apply Subtype.ext
  change (F q * F b) v.val = (F b * F q) v.val
  rw [(hc.commute q b).eq]

theorem survives {x z t : A} (hx : x ∈ M) (hz : z ∈ M) (ht : t ∈ M)
    (hs : ¬ Rare u P (operatorEvent F x z t)) :
    ¬ Rare u P (operatorEvent h.op ⟨x,hx⟩ ⟨z,hz⟩ ⟨t,ht⟩) :=
  fun hr => hs (hr.mono fun _ hp => Subtype.ext hp)

end Restricts

end Pythagorean.Labels
