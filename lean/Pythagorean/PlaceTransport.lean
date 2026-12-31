import Pythagorean.ScalarRow

/-!
# Transport of a scalar equation and its alternatives through an embedding
-/

noncomputable section

namespace Pythagorean.Commuting

open Labels Set

variable {S R : Type} [CommRing S] [CommRing R] {f : D → Sˣ} {E : Set Param}
  {a b c : S} {φ : S →+* R}

abbrev place (φ : S →+* R) : Sˣ →* Rˣ := Units.map φ.toMonoidHom

theorem place_injective (hi : Function.Injective φ) : Function.Injective (place φ) :=
  fun _ _ he => Units.ext (hi (congrArg Units.val he))

theorem place_defect (hi : Function.Injective φ) :
    FiniteDefect (place φ ∘ f) ↔ FiniteDefect f := by
  refine ⟨fun h => h.transfer ?_,fun h => h.map _⟩
  intro p q he
  apply place_injective hi
  simp only [errorValue,map_mul,map_inv]
  exact he

theorem map_row (hi : Function.Injective φ) :
    Row (place φ ∘ f) E (φ a) (φ b) (φ c) ↔ Row f E a b c := by
  have hh (p : Param) : φ a * lhs (place φ ∘ f) p + φ b * rhs (place φ ∘ f) p + φ c = 0 ↔
      a * lhs f p + b * rhs f p + c = 0 := by
    change φ a * φ (lhs f p) + φ b * φ (rhs f p) + φ c = 0 ↔ _
    rw [← map_mul,← map_mul,← map_add,← map_add,← map_zero φ,hi.eq_iff]
  exact ⟨fun h p hp => (hh p).mp (h p hp),fun h p hp => (hh p).mpr (h p hp)⟩

variable [Algebra ℚ S] [Algebra ℚ R]

def Classified (f : D → Sˣ) : Prop :=
  (range f).Finite ∨ (range (deform f square)).Finite

theorem place_deform (φ : S →+* R) :
    deform (place φ ∘ f) square = place φ ∘ deform f square := by
  have hh : φ.comp (algebraMap ℚ S) = algebraMap ℚ R := Subsingleton.elim _ _
  have hm (q : D) : place φ (scalar S square q) = scalar R square q :=
    Units.ext (DFunLike.congr_fun hh ((square q):ℚ))
  funext q
  simp only [Function.comp_apply,deform,map_div,hm]

theorem classify_iff (hi : Function.Injective φ) :
    Classified (place φ ∘ f) ↔ Classified f := by
  have h (g : D → Sˣ) : (range (place φ ∘ g)).Finite ↔ (range g).Finite := by
    rw [range_comp]
    exact Set.finite_image_iff (place_injective hi).injOn
  rw [Classified,Classified,place_deform,h,h]

end Pythagorean.Commuting

