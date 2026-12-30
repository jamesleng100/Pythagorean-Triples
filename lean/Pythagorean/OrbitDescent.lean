import Pythagorean.SubQ
import Pythagorean.Corrections
import Pythagorean.CentralSystem

/-!
# Returning from finite central kernel image to the original labels
-/

noncomputable section

namespace Pythagorean.Labels

open Filter Set

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {l : D → H} {γ : D → Λ}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

def normalizedRange (R : H →* AddAut A) (l : D → H) (z : A) : Set (SpanQ A) :=
  range fun q => (q.val^2)⁻¹ • embedQ A (R (l q) z)

theorem CentralRelation.descent (h : CentralRelation σ R l u P x z t)
    (hf : (normalizedRange (centralRep σ R t) h.lift h.v₂).Finite) :
    (normalizedRange R l z).Finite := by
  apply (hf.image (subQ (coreGroup σ R t))).subset
  rintro _ ⟨q,rfl⟩
  refine ⟨_, ⟨q,rfl⟩,?_⟩
  rw [map_smul,subQ_embed]
  rfl

theorem select_of_range {b : H} (h : FiniteChange γ (fun q => σ (l q)))
    (ho : Function.Surjective σ) (hf : (normalizedRange R l (R b z)).Finite) :
    SelectedFinite σ γ (actionQ R z) (intoQ R z (baseLabel R z)) := by
  classical
  obtain ⟨B,hB⟩ := h.symm.lift ho
  let F := subQ (cyclic R z)
  have hX : (F ⁻¹' (normalizedRange R l (R b z))).Finite :=
    hf.preimage (subQ_injective _).injOn
  refine ⟨b,B,hX.toFinset,fun q => ⟨l q,hB q,hX.mem_toFinset.mpr ?_⟩⟩
  apply mem_range.mpr
  refine ⟨q,?_⟩
  unfold F
  rw [actionQ_integral,actionQ_integral,map_smul,subQ_embed]
  rfl

theorem RationalFinite.of_central (hk : SmallKernel σ R) (ho : Function.Surjective σ)
    (hc : FiniteChange γ (fun q => σ (l q))) {b : H}
    (h : CentralRelation σ R l u P x (R b z) t)
    (hf : (normalizedRange (centralRep σ R t) h.lift h.v₂).Finite) :
    RationalFinite σ γ R z :=
  (select_of_range hc ho (h.descent hf)).rational hk

end Pythagorean.Labels
