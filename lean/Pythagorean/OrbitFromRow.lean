import Pythagorean.RecoverRow

/-!
# The aligned first value fixes a normalized orbit in the effective ring
-/

noncomputable section

namespace Pythagorean.Commuting

open Set Labels Infinitesimal

variable {R M ι : Type} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {I : Ideal R} {g : D → Rˣ} {E : Set Param} {x z t : M}
  {u : ι → Weights} {P : Ultrafilter ι}

theorem alignment_active (h : Evidence g I E x z t) (ht : RotationTest u P)
    (he : ¬ Rare u P E) (hd : FiniteDefect g)
    (hf : (range (residues I (deform g square))).Finite)
    (tr : RespectsTriangles u P) (had : AdditiveEstimate) :
    ¬ Rare u P (aligned g x z t) := by
  obtain ⟨A,hA,hp,hf'⟩ := Pinned.choose he hf
  have ha : Evidence g I A x z t :=
    ⟨h.first,h.second,h.third,fun p hh => h.holds p (hA hh)⟩
  obtain ⟨a,b,c,hh⟩ := ha.prepare ht hp hf'
  intro hn
  apply hp
  apply ((hh.alignment ha tr had hd).union hn).mono
  intro p h'
  by_cases hx : p ∈ aligned g x z t
  · exact Or.inr hx
  exact Or.inl ⟨h',hx⟩

theorem Evidence.finite_orbit (h : Evidence g I E x z t) (hi : I ≠ ⊤)
    (ht : RotationTest u P) (he : ¬ Rare u P E) (hd : FiniteDefect g)
    (ha : Escaping g M u P) (hs : ScalarProblem square u P)
    (hp : PrincipalProblem ℚ u P) (tr : RespectsTriangles u P) (had : AdditiveEstimate) :
    (range fun q => (deform g square q:R) • z).Finite := by
  have hf := (h.normalized_residues hi ht he hd ha hs hp).2
  have hh := alignment_active h ht he hd hf tr had
  obtain ⟨p,hp'⟩ : (aligned g x z t).Nonempty := by
    by_contra hn
    exact hh ((Rare.empty u P).mono fun p hp => (hn ⟨p,hp⟩).elim)
  let f := deform g square
  let φ := residue I
  have hd' : FiniteDefect (fun q => φ (f q)) := (finite_change hd square).map φ
  have hpos : ¬ Rare u P {r | φ (f (legOne r)) = φ (f (legOne p))} := by
    intro hr
    apply hh
    refine hr.mono fun r h' => ?_
    apply Units.ext
    apply Ideal.Quotient.eq.mpr
    apply (h.first.iff_zero _).mpr
    change (lhs f r - lhs f p) • x = 0
    rw [sub_smul,sub_eq_zero]
    exact (eq_neg_of_add_eq_zero_left h'.1).trans (eq_neg_of_add_eq_zero_left hp'.1).symm
  have h₀ : CompactTest u P legOne := ht.first
  have hi' := h₀.finite_defect hd' _ hpos
  let j := Function.invFun (fun q => φ (f q))
  apply (hi'.image (fun v => (f (j v):R) • z)).subset
  rintro _ ⟨q,rfl⟩
  refine ⟨_,⟨q,rfl⟩,?_⟩
  have heq : φ (f (j (φ (f q)))) = φ (f q) := Function.invFun_eq ⟨q,rfl⟩
  have hz : (f (j (φ (f q))):R) - (f q:R) ∈ I :=
    Ideal.Quotient.eq.mp (congrArg Units.val heq)
  have hw := (h.second.iff_zero _).mp hz
  rw [sub_smul,sub_eq_zero] at hw
  exact hw

end Pythagorean.Commuting

