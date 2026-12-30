import Pythagorean.OperatorRestriction

/-!
# Lifting commuting operators to the rational span

To transfer escape choose one solution in the proposed collision set
and clear the denominator of its input vector. Every other solution
then has the same integral output.
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A ι : Type} [AddCommGroup A] {F : D → AddAut A}
  {u : ι → Weights} {P : Ultrafilter ι} {r : Param → D}

def autQ (A : Type) [AddCommGroup A] : AddAut A →* AddAut (SpanQ A) where
  toFun f := (f.toIntLinearEquiv.baseChange ℤ ℚ A A).toAddEquiv
  map_one' := by
    change ((1 : A ≃ₗ[ℤ] A).baseChange ℤ ℚ A A).toAddEquiv = _
    rw [LinearEquiv.baseChange_one]
    rfl
  map_mul' f g := by
    change ((f.toIntLinearEquiv * g.toIntLinearEquiv).baseChange ℤ ℚ A A).toAddEquiv = _
    rw [LinearEquiv.baseChange_mul]
    rfl

theorem autQ_embed (f : AddAut A) (a : A) :
    autQ A f (embedQ A a) = embedQ A (f a) := rfl

theorem autQ_linear (f : AddAut A) (c : ℚ) (v : SpanQ A) :
    autQ A f (c • v) = c • autQ A f v :=
  map_smul (f.toIntLinearEquiv.baseChange ℤ ℚ A A) _ _

theorem Avoids.rational (h : Avoids F u P r) (hi : Function.Injective (embedQ A)) :
    Avoids (fun q => autQ A (F q)) u P r := by
  intro x hx z
  let E := {p | autQ A (F (r p)) x = z}
  by_cases hn : E.Nonempty
  · obtain ⟨j,hj⟩ := hn
    obtain ⟨n,hn,a,ha⟩ := embedQ_clears x
    have ha₀ : a ≠ 0 := by
      intro he
      have h₀ : (n:ℚ) • x = 0 := by rw [Nat.cast_smul_eq_nsmul,ha,he,map_zero]
      have hne : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      apply hx
      simpa only [inv_smul_smul₀ hne,smul_zero] using congrArg (fun v => (n:ℚ)⁻¹ • v) h₀
    have hout (p : Param) (hp : p ∈ E) : embedQ A (F (r p) a) = n • z := by
      rw [← autQ_embed,← ha,map_nsmul,show autQ A (F (r p)) x = z from hp]
    exact (h a ha₀ (F (r j) a)).mono fun p hp => hi ((hout p hp).trans (hout j hj).symm)
  · exact (Rare.empty u P).mono fun p hp => (hn ⟨p,hp⟩).elim

theorem CommutingOperators.rational (h : CommutingOperators F u P)
    (hi : Function.Injective (embedQ A)) :
    CommutingOperators (fun q => autQ A (F q)) u P :=
  ⟨fun q j => (h.commute q j).map (autQ A), defect_comp h.defect (autQ A),
    h.first.rational hi,h.second.rational hi,h.ratio.rational hi⟩

theorem rational_survives {x z t : A} (hs : ¬ Rare u P (operatorEvent F x z t)) :
    ¬ Rare u P (operatorEvent (fun q => autQ A (F q)) (embedQ A x) (embedQ A z) (embedQ A t)) := by
  intro hr
  apply hs
  apply hr.mono
  intro p hp
  change embedQ A (F (legOne p) x) + embedQ A (F (legTwo p) z) + embedQ A t = 0
  rw [← map_add,← map_add,show F (legOne p) x + F (legTwo p) z + t = 0 from hp,map_zero]

end Pythagorean.Labels
