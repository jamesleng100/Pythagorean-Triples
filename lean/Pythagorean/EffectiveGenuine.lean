import Pythagorean.EffectiveModule
import Pythagorean.ResidueCriterion

/-!
# An honest homomorphism on the effective module
-/

noncomputable section

namespace Pythagorean.Commuting

open Set Bohr

variable {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {I : Ideal R} {g : D → Rˣ} {x z t : M} {E : Set Param}
  {u : ι → Weights} {P : Ultrafilter ι}

def Genuine.hom (h : Genuine g I) : D →* (R ⧸ I)ˣ := by
  have hh (q r : D) : reduced I g (q*r) = reduced I g q * reduced I g r := by
    apply Units.ext
    change Ideal.Quotient.mk I (g (q*r):R) =
      Ideal.Quotient.mk I (g q:R) * Ideal.Quotient.mk I (g r:R)
    rw [← map_mul]
    exact Ideal.Quotient.eq.mpr (h q r)
  exact ⟨⟨reduced I g,by
    apply mul_left_cancel (a := reduced I g 1)
    rw [mul_one,← hh,one_mul]⟩,hh⟩

theorem Genuine.nilpotent (h : Genuine g I) (hp : Principal g I) (q : D) :
    IsNilpotent ((h.hom q : R ⧸ I)-1) := by
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (hp q)
  refine ⟨n,?_⟩
  change (Ideal.Quotient.mk I (g q:R)-1)^n = 0
  rw [← map_one (Ideal.Quotient.mk I),← map_sub,← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hn

def Faithful (R : Type) [CommRing R] [Module R M] (v : M) :=
  ∀ a : R, a • v = 0 → a = 0

variable [Module (R ⧸ I) (killedBy M I)]
  (hl : ∀ (a : R) (v : killedBy M I), Ideal.Quotient.mk I a • v = a • v)

include hl in
theorem Common.faithful (h : Common I x) : Faithful (R ⧸ I) (⟨x,h.killed⟩ : killedBy M I) := by
  intro a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [hl,Ideal.Quotient.eq_zero_iff_mem,h.iff_zero]
  exact fun he => congrArg Subtype.val he

include hl in
theorem Evidence.effective_data (h : Evidence g I E x z t) (hg : Genuine g I) (p : Param)
    (hp : p ∈ E) :
    lhs hg.hom p • (⟨x,h.first.killed⟩ : killedBy M I) +
      rhs hg.hom p • (⟨z,h.second.killed⟩ : killedBy M I) +
        (⟨t,h.third.killed⟩ : killedBy M I) = 0 := by
  change Ideal.Quotient.mk I (lhs g p) • _ + Ideal.Quotient.mk I (rhs g p) • _ + _ = _
  rw [hl,hl]
  exact Subtype.ext (h.holds p hp)

omit [Module (R ⧸ I) (killedBy M I)] in
theorem Evidence.determines (h : Evidence g I E x z t) (hg : Genuine g I) :
    Determines hg.hom E := by
  intro p hp q hq he
  have hh : rhs g q - rhs g p ∈ I :=
    Ideal.Quotient.eq.mp (congrArg Units.val he.symm)
  have hd := difference (h.holds p hp) (h.holds q hq)
  rw [(h.second.iff_zero _).mp hh] at hd
  exact Units.ext (Ideal.Quotient.eq.mpr ((h.first.iff_zero _).mpr hd))

omit [Module (R ⧸ I) (killedBy M I)] in
theorem Evidence.infinite (h : Evidence g I E x z t) (he : ¬ Rare u P E)
    (hi : I ≠ ⊤) (hg : Genuine g I) (ha : Escaping g M u P) : (range hg.hom).Infinite := by
  intro hf
  have hx : x ≠ 0 := by
    intro he'
    exact hi (I.eq_top_of_isUnit_mem ((h.first.iff_zero 1).mpr (by rw [he',smul_zero])) isUnit_one)
  obtain ⟨b,hb⟩ := pick_label he (hg.hom ∘ legOne) (hf.subset (range_comp_subset_range _ _))
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (b : R ⧸ I)
  apply hb
  refine (ha x hx (r • x)).mono fun p hp => ?_
  have hh : Ideal.Quotient.mk I (lhs g p) = (b:R ⧸ I) := congrArg Units.val hp.2
  rw [← hr] at hh
  have hz := (h.first.iff_zero _).mp (Ideal.Quotient.eq.mp hh)
  rw [sub_smul,sub_eq_zero] at hz
  exact hz

end Pythagorean.Commuting

