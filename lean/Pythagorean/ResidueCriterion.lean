import Pythagorean.Distinguish
import Pythagorean.ApplyMultiple

/-!
# Eliminating ordinary residues under the genuine unipotent input

The finite list of representatives is chosen in the original group.
No embedding of the representation into a root extension is needed.
-/

noncomputable section

namespace Pythagorean.Commuting

open Labels Set

variable {K R M ι : Type} [Field K] [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
  {u : ι → Weights} {P : Ultrafilter ι} {I J : Ideal R} {E : Set Param}
  {g : D → Rˣ} {w : D →* Kˣ} {x z t : M}

/-- Principal units acting genuinely on the effective module. -/
def PrincipalProblem (K : Type) [Field K] (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {R M : Type} [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
    (g : D → Rˣ) (I : Ideal R), I ≠ ⊤ → Principal g I → Genuine g I →
      Escaping g M u P → ∀ E (x z t : M), Evidence g I E x z t → Rare u P E

variable {b : Places I → Prop} [DecidablePred b]

theorem principal_correction (hf : (range (profile I g w b)).Finite)
    (h : ∀ L ∈ J.minimalPrimes, ∃ i : Places I, ¬ b i ∧ i.val ≤ L) :
    ∃ f, FiniteChange g f ∧ Principal f J := by
  classical
  let F := profile I g w b
  let k := Function.invFun F
  let f := fun q => g q / g (k (F q))
  have hk (q) : F (k (F q)) = F q := Function.invFun_eq ⟨q,rfl⟩
  have hs := hf.image (g ∘ k)
  refine ⟨f,⟨hs.toFinset,fun q => ⟨g (k (F q)),hs.mem_toFinset.mpr ⟨F q,⟨q,rfl⟩,rfl⟩,
    by unfold f; rw [mul_comm,div_mul_cancel]⟩⟩,?_⟩
  intro q
  apply Ideal.mem_radical_iff.mpr
  apply vanish_power
  intro L hL
  obtain ⟨j,hj,hle⟩ := h L hL
  have hh : residue j.val (g (k (F q))) = residue j.val (g q) := by
    have h' := congrFun (hk q) j
    change profile I g w b (k (F q)) j = profile I g w b q j at h'
    simpa only [profile,if_neg hj,reduced] using h'
  apply hle
  have he : residue j.val (f q) = 1 := by unfold f; rw [map_div,hh,div_self']
  exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp (congrArg Units.val he)

theorem Evidence.exclude_ordinary (h : Evidence g I E x z t) (he : ¬ Rare u P E)
    (hg : FiniteDefect g) (ha : Escaping g M u P) (hp : PrincipalProblem K u P)
    (hw : ∀ j, b j → SquareLaw w) (hf : (range (profile I g w b)).Finite) :
    ∀ j, b j := by
  intro j
  by_contra hj
  obtain ⟨d,hd,h'⟩ := ordinary_multiple h.first hw hf j hj
  obtain ⟨f,hc,hf'⟩ := principal_correction hf h'
  obtain ⟨J,A,v,r,y,hJ,hh,hn,h₁,h₂⟩ := h.make_genuine he hg hc d hd hf'
  exact hn (hp f J hJ h₁ h₂ (escape_change ha hc) A v r y hh)

def residues (I : Ideal R) (f : D → Rˣ) (q : D) (j : Places I) := reduced j.val f q

theorem Evidence.normalized_residues (h : Evidence g I E x z t) (hi : I ≠ ⊤)
    (ht : RotationTest u P) (he : ¬ Rare u P E) (hg : FiniteDefect g)
    (ha : Escaping g M u P) (hs : ScalarProblem w u P) (hp : PrincipalProblem K u P) :
    SquareLaw w ∧ (range (residues I (deform g w))).Finite := by
  obtain ⟨b,hb,hw,hf⟩ := h.joint ht he hg hs
  obtain ⟨j⟩ := Ideal.nonempty_minimalPrimes hi
  have hh := h.exclude_ordinary he hg ha hp hw hf
  refine ⟨hw j (hh j),?_⟩
  have heq : profile I g w b = residues I (deform g w) := by
    funext q i
    rw [profile,if_pos (hh i)]
    rfl
  rwa [heq] at hf

end Pythagorean.Commuting

