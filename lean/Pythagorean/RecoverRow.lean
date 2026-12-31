import Pythagorean.NormalUnits

/-!
# Recovering alignment in the original module
-/

noncomputable section

namespace Pythagorean.Commuting

open Set Labels Infinitesimal

variable {R M ι : Type} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {I : Ideal R} {a b c : R} {g : D → Rˣ} {E : Set Param} {x z t : M}
  {u : ι → Weights} {P : Ultrafilter ι}

theorem row_errors (ht : RespectsTriangles u P) (had : AdditiveEstimate) (hd : FiniteDefect g)
    (h : Row g E a b c) (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c)
    (hj : ∀ p ∈ E, a*lhs (deform g square) p + c ∈ Ideal.jacobson (⊥ : Ideal R) ∧
      b*rhs (deform g square) p + c ∈ Ideal.jacobson (⊥ : Ideal R)) :
    Rare u P (E \ {p | a*lhs (deform g square) p + c = 0 ∧
      b*rhs (deform g square) p + c = 0}) := by
  obtain ⟨A,rfl⟩ := ha
  obtain ⟨B,rfl⟩ := hb
  have hn := hc.neg
  obtain ⟨C,hC⟩ := hn
  refine (normal_forces (a := A) (b := B) (c := C) (E := E) ht had (finite_change hd square) ?_ ?_).mono ?_
  · intro p hp
    rw [hC]
    exact eq_neg_of_add_eq_zero_left (h.scaled square hp rfl rfl)
  · intro p hp
    rw [hC,sub_neg_eq_add,sub_neg_eq_add]
    exact hj p hp
  · intro p hp
    refine ⟨hp.1,fun he => hp.2 ?_⟩
    change (A:R) * lhs (deform g square) p = C ∧ (B:R) * rhs (deform g square) p = C at he
    rw [hC] at he
    exact ⟨eq_neg_of_add_eq_zero_left he.1,eq_neg_of_add_eq_zero_left he.2⟩

theorem Prepared.recover (h : Prepared I g E x z t a b c)
    (hx : Common I x) (hz : Common I z) (hv : Common I t) (p : Param)
    (h₁ : a * lhs (deform g square) p + c ∈ I) (h₂ : b * rhs (deform g square) p + c ∈ I) :
    lhs (deform g square) p • x + t = 0 ∧ rhs (deform g square) p • z + t = 0 := by
  constructor
  · apply unit_cancel_smul h.unitA
    · intro d hd
      rw [smul_add,smul_comm d, (hx.iff_zero _).mp hd,(hv.iff_zero _).mp hd,smul_zero,zero_add]
    · rw [smul_add,h.third,← mul_smul,← add_smul]
      exact (hx.iff_zero _).mp h₁
  · apply unit_cancel_smul h.unitA
    · intro d hd
      rw [smul_add,smul_comm d,(hz.iff_zero _).mp hd,(hv.iff_zero _).mp hd,smul_zero,zero_add]
    · rw [smul_add,smul_comm a,h.first,h.third,smul_comm _ b,← mul_smul,← add_smul]
      exact (hx.iff_zero _).mp h₂

def aligned (g : D → Rˣ) (x z t : M) : Set Param :=
  {p | lhs (deform g square) p • x + t = 0 ∧ rhs (deform g square) p • z + t = 0}

theorem Prepared.alignment (h : Prepared I g E x z t a b c)
    (he : Evidence g I E x z t) (ht : RespectsTriangles u P) (had : AdditiveEstimate)
    (hd : FiniteDefect g) : Rare u P (E \ aligned g x z t) := by
  let φ := Ideal.Quotient.mk I
  let f := deform (reduced I g) square
  have hf (q) : φ (deform g square q : R) = (f q : R ⧸ I) :=
    congrArg Units.val (reduce_deform I g square q)
  have hc (p : Param) : φ (a*lhs (deform g square) p + c) = φ a * lhs f p + φ c ∧
      φ (b*rhs (deform g square) p + c) = φ b * rhs f p + φ c := by
    simp only [map_add,map_mul,lhs,rhs,hf,and_self]
  have hj (p) (hp : p ∈ E) :
      φ a * lhs f p + φ c ∈ Ideal.jacobson (⊥ : Ideal (R ⧸ I)) ∧
      φ b * rhs f p + φ c ∈ Ideal.jacobson (⊥ : Ideal (R ⧸ I)) := by
    rw [← (hc p).1,← (hc p).2]
    exact ⟨jacobson_mod (fun _ hJ => (h.align p hp _ hJ).1),
      jacobson_mod (fun _ hJ => (h.align p hp _ hJ).2)⟩
  have hd' : FiniteDefect (reduced I g) := hd.map (residue I)
  apply (row_errors ht had hd' (h.row.over le_rfl) (unit_mod h.unitA)
    (unit_mod h.unitB) (unit_mod h.unitC) hj).mono
  intro p hp
  refine ⟨hp.1,fun h' => hp.2 ?_⟩
  exact h.recover he.first he.second he.third p
    (Ideal.Quotient.eq_zero_iff_mem.mp ((hc p).1.trans h'.1))
    (Ideal.Quotient.eq_zero_iff_mem.mp ((hc p).2.trans h'.2))

end Pythagorean.Commuting

