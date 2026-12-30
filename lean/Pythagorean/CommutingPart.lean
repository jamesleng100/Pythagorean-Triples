import Pythagorean.DefectLift

/-!
# Restricting to the labels where specified lifts commute

The commutators lie in the kernel and therefore act centrally. Their
common fixed subgroup is invariant even under lifts not on the list.
-/

noncomputable section

namespace Pythagorean.Labels

variable {A H Λ : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {m : D → H}

def swapError (g j : H) := (j*g)⁻¹*(g*j)

theorem swapError_kernel (σ : H →* Λ) (g j : H) : σ (swapError g j) = 1 := by
  unfold swapError
  rw [map_mul,map_inv,map_mul,map_mul,mul_comm (σ j),inv_mul_cancel]

def commutingPart (R : H →* AddAut A) (m : D → H) : AddSubgroup A :=
  fixedGroup R (Set.range fun p : D × D => swapError (m p.1) (m p.2))

theorem mem_commutingPart {v : A} :
    v ∈ commutingPart R m ↔ ∀ q r, R (m q) (R (m r) v) = R (m r) (R (m q) v) := by
  have h (q r : D) : R (swapError (m q) (m r)) v = v ↔
      R (m q) (R (m r) v) = R (m r) (R (m q) v) := by
    let g := m q
    let j := m r
    refine (R (j*g)).injective.eq_iff.symm.trans ?_
    change ((R (j*g) * R ((j*g)⁻¹*(g*j))) v = R (j*g) v) ↔ _
    rw [← map_mul,mul_inv_cancel_left,map_mul R g j,map_mul R j g]
    rfl
  constructor
  · intro hv q r
    exact (h q r).mp (hv _ ⟨(q,r),rfl⟩)
  · rintro hv _ ⟨⟨q,r⟩,rfl⟩
    exact (h q r).mpr (hv q r)

theorem CentralKernel.stable (hk : CentralKernel σ R) (g : H)
    {v : A} (hv : v ∈ commutingPart R m) : R g v ∈ commutingPart R m := by
  rintro _ ⟨⟨q,r⟩,rfl⟩
  let k := swapError (m q) (m r)
  have hc := hk.commutes g k (swapError_kernel σ _ _)
  have hh : R k v = v := hv _ ⟨(q,r),rfl⟩
  change (R k * R g) v = _
  rw [hc.symm.eq]
  change R g (R k v) = _
  rw [hh]

def CentralKernel.restrict (hk : CentralKernel σ R) (m : D → H) :
    H →* AddAut (commutingPart R m) where
  toFun g := {
    toFun v := ⟨R g v.val,hk.stable g v.2⟩
    invFun v := ⟨R g⁻¹ v.val,hk.stable g⁻¹ v.2⟩
    left_inv v := by
      apply Subtype.ext
      change (R g⁻¹ * R g) v.val = v.val
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    right_inv v := by
      apply Subtype.ext
      change (R g * R g⁻¹) v.val = v.val
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    map_add' x y := Subtype.ext (map_add (R g) _ _)
  }
  map_one' := by
    apply AddEquiv.ext
    intro v
    apply Subtype.ext
    change R 1 v.val = v.val
    rw [map_one]
    rfl
  map_mul' g j := by
    apply AddEquiv.ext
    intro v
    apply Subtype.ext
    change R (g*j) v.val = R g (R j v.val)
    rw [map_mul]
    rfl

theorem CentralKernel.restrict_commute (hk : CentralKernel σ R) (m : D → H) (q r : D) :
    Commute (hk.restrict m (m q)) (hk.restrict m (m r)) := by
  apply AddEquiv.ext
  intro v
  exact Subtype.ext (mem_commutingPart.mp v.2 q r)

theorem CentralKernel.restrict_kernel (hk : CentralKernel σ R) (m : D → H) :
    CentralKernel σ (hk.restrict m) := by
  classical
  constructor
  · obtain ⟨B,hB⟩ := hk.finite
    let j := Function.invFun R
    refine ⟨B.image (fun f => hk.restrict m (j f)),?_⟩
    intro k he
    refine Finset.mem_image.mpr ⟨_,hB k he,?_⟩
    apply AddEquiv.ext
    intro v
    apply Subtype.ext
    change R (j (R k)) v.val = R k v.val
    rw [show R (j (R k)) = R k from Function.invFun_eq ⟨k,rfl⟩]
  · intro g d hd
    apply AddEquiv.ext
    intro v
    apply Subtype.ext
    change (R g * R d) v.val = (R d * R g) v.val
    rw [(hk.commutes g d hd).eq]

end Pythagorean.Labels
