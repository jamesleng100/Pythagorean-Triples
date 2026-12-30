import Pythagorean.CentralAction
import Pythagorean.CentralRelation

/-!
# The arithmetic system after removing the noncentral kernel

Onto-ness of the original map need not survive the restriction. At this
stage every quotient value already has a designated lift.
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {l : D → H} {r : Param → D}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

structure CentralSystem (σ : H →* Λ) (R : H →* AddAut A) (l : D → H)
    (u : ι → Weights) (P : Ultrafilter ι) : Prop where
  kernel : CentralKernel σ R
  defect : FiniteDefect (fun q => σ (l q))
  first : escapes σ (fun q => σ (l q)) R u P legOne
  second : escapes σ (fun q => σ (l q)) R u P legTwo
  ratio : escapes σ (fun q => σ (l q)) R u P legRatio

namespace CentralRelation

variable (h : CentralRelation σ R l u P x z t)

include h in
theorem lift_escapes (he : escapes σ (fun q => σ (l q)) R u P r) :
    escapes (centralMap σ R t) (fun q => σ (l q)) (centralRep σ R t) u P r := by
  intro a ha b
  have hn : a.val ≠ 0 := fun h₀ => ha (Subtype.ext h₀)
  apply (he a.val hn b.val).mono
  rintro p ⟨g,hg,hb⟩
  exact ⟨g.val,hg,congrArg Subtype.val hb⟩

def lift (q : D) : centralLifts σ R t := ⟨l q,h.central q⟩

def v₁ : coreGroup σ R t := ⟨x,mem_coreGroup h.first⟩
def v₂ : coreGroup σ R t := ⟨z,mem_coreGroup h.second⟩
def v₃ (σ : H →* Λ) (R : H →* AddAut A) (t : A) : coreGroup σ R t :=
  ⟨t,mem_coreGroup rfl⟩

theorem system (hk : SmallKernel σ R) :
    CentralSystem (centralMap σ R t) (centralRep σ R t) h.lift u P :=
  ⟨hk.centralKernel t,h.escape.defect,h.lift_escapes h.escape.first,
    h.lift_escapes h.escape.second,h.lift_escapes h.escape.ratio⟩

theorem exact_survival :
    ¬ Rare u P (exactEvent (centralRep σ R t) h.lift h.v₁ h.v₂ (v₃ σ R t)) := by
  intro hr
  apply h.survives
  exact hr.mono fun p hp => Subtype.ext hp

end CentralRelation

end Pythagorean.Labels
